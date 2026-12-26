import Equational.Horn.Universal
import Equational.Reflect
import Equational.Bridge

namespace Equational.Horn
theorem allCons {X : Type} {P : X → Prop} {x : X} {l : List X}
    (h : P x) (t : ∀ a ∈ l, P a) : ∀ a ∈ x::l, P a := by
  intro a k
  rcases List.mem_cons.mp k with rfl|k
  · exact h
  · exact t a k

theorem forallNil {X : Type} (p : X → Prop) : (∀ x ∈ ([] : List X), p x) ↔ True := by simp
namespace Generate
open Lean Meta Elab Command Parser.Term Reflect

inductive Atomic where
  | eq (x y : Tree)
  | rel (field : Name) (args : Array Tree)
  deriving Inhabited
structure Rule where
  op : Op
  premises : Array Atomic
  goal : Option Atomic
  deriving Inhabited

private def atom (fs rs : Array (Op × Expr)) (xs : Array Expr) (proj : Name)
    (A t : Expr) : MetaM Atomic := do
  if let some (α,x,y) := t.eq? then
    unless α == A do throwError "expected equality on the carrier in {proj}"
    return .eq (← reify fs xs proj x) (← reify fs xs proj y)
  let t := t.consumeMData
  for (r,g) in rs do
    if r.arity ≤ t.getAppNumArgs && (← isDefEq (t.stripArgsN r.arity) g) then
      return .rel r.field (← (t.getAppArgsN r.arity).mapM (reify fs xs proj))
  throwError "expected an equation or relation application in {proj}, got {t}"

private def readClass (cls : Name) : MetaM (Array Op × Array Op × Array Rule) := do
  let env ← getEnv
  unless isClass env cls && isStructure env cls do throwError "expected a class"
  let d ← getConstInfoInduct cls
  unless d.numParams == 1 && d.numIndices == 0 && d.levelParams.length == 1 do
    throwError "expected one universe-polymorphic carrier"
  forallTelescope d.type fun params _ => do
    let A := params[0]!
    withLocalDeclD `self (mkApp (mkConst cls (d.levelParams.map Level.param)) A) fun self => do
      let mut fs : Array (Op × Expr) := #[]
      let mut rs : Array (Op × Expr) := #[]
      let mut laws : Array Rule := #[]
      for field in getStructureFieldsFlattened env cls false do
        let fn ← mkProjection self field
        let path ← projections A self fn
        let some proj := path.back? | throwError "missing projection"
        let (op,kind) ← forallTelescope (← inferType fn) fun args t => do
          let mut xs := #[]
          let mut ps := #[]
          for x in args do
            let ty ← inferType x
            if ty == A then
              unless ps.isEmpty do throwError "quantify variables before premises"
              xs := xs.push x
            else
              ps := ps.push (← atom fs rs xs proj A ty)
          let op := Op.mk field xs.size proj path.pop
          if t == A || t.isProp then
            unless ps.isEmpty do throwError "conditional operations are unsupported"
            return (op,Sum.inl t.isProp)
          let goal ← if t.isConstOf ``False then pure none else some <$> atom fs rs xs proj A t
          return (op,Sum.inr (Rule.mk op ps goal))
        match kind with
        | .inl true => rs := rs.push (op,fn)
        | .inl false => fs := fs.push (op,fn)
        | .inr l => laws := laws.push l
      return (fs.map Prod.fst,rs.map Prod.fst,laws)

private def num (n : Nat) : Lean.Term := ⟨Syntax.mkNumLit (toString n)⟩
private def tuple (xs : Array Lean.Term) : CommandElabM Lean.Term := do
  let mut t ← `(Equational.nil)
  for x in xs.reverse do t ← `(Equational.cons $x $t)
  return t
private partial def expr (cls : Name) : Tree → CommandElabM Lean.Term
  | .var i => `(Equational.Term.var $(num i))
  | .app f args => do
    let v ← tuple (← args.mapM (expr cls))
    `(Equational.Term.app $(mkCIdent (cls ++ `Func ++ f)) $v)
private def encode (cls : Name) : Atomic → CommandElabM Lean.Term
  | .eq x y => do
    let l ← expr cls x
    let r ← expr cls y
    `(Fact.eq $l $r)
  | .rel p args => do
    let v ← tuple (← args.mapM (expr cls))
    `(Fact.rel $(mkCIdent (cls ++ `Rel ++ p)) $v)

private def family (id : Name) (ops : Array Op) : CommandElabM Unit := do
  let ty := mkIdent id
  let ctors ← ops.mapM fun op =>
    `(Parser.Command.ctor| | $(mkIdent op.field):ident : $ty $(num op.arity))
  elabCommand (← `(inductive $ty:ident : Nat → Type where $ctors:ctor*))

private def project (op : Op) (args : Array Lean.Term) : CommandElabM Lean.Term := do
  let mut obj ← `(c)
  for f in op.path do obj ← `(@$(mkCIdent f) A $obj)
  let vs ← (Array.range op.arity).mapM fun i => `(xs $(num i))
  `(@$(mkCIdent op.proj) A $obj $vs* $args*)

private def reader (id : Name) (ops : Array Op) (ty : Lean.Term) : CommandElabM Lean.Term := do
  if ops.isEmpty then return ← `(fun {_} f => nomatch f)
  let cs ← ops.mapM fun op => do
    let rhs ← project op #[]
    `(fun xs => $rhs)
  `(fun {n} f => @$(mkCIdent (id ++ `casesOn)) (fun k _ => (Fin k → A) → $ty) n f $cs*)

private def proof (rs : Array Rule) : CommandElabM Lean.Term := do
  let mut p ← `(fun _ h => nomatch h)
  for r in rs.reverse do
    let args ← (Array.range r.premises.size).mapM fun i => do
      let mut h ← `(List.Mem.head _)
      for _ in [:i] do h ← `(List.Mem.tail _ $h)
      `(hyps _ $h)
    let rhs ← project r.op args
    p ← `(allCons (fun xs hyps => $rhs) $p)
  return p

private def args (n : Nat) (fn : Lean.Term → CommandElabM Lean.Term) : CommandElabM Lean.Term := do
  let xs ← (Array.range n).mapM fun _ => mkIdent <$> liftCoreM (mkFreshUserName `x)
  let v ← tuple (xs.map fun x => ⟨x.raw⟩)
  let t ← fn v
  if xs.isEmpty then return t
  `(fun $xs* => $t)

private def back (cls : Name) (fs rs : Array Op) (laws : Array Rule) : CommandElabM Unit := do
  let mut fields := #[]
  for op in fs do
    let sym := mkCIdent (cls ++ `Func ++ op.field)
    let t ← args op.arity fun x => `(M.act $sym $x)
    fields := fields.push (← `(structInstField| $(mkIdent op.field):ident := $t))
  for op in rs do
    let sym := mkCIdent (cls ++ `Rel ++ op.field)
    let t ← args op.arity fun x => `(M.rel $sym $x)
    fields := fields.push (← `(structInstField| $(mkIdent op.field):ident := $t))
  let mut i := 0
  let mut j := 0
  for l in laws do
    let mut h ← `(List.Mem.head _)
    let k := if l.goal.isSome then i else j
    for _ in [:k] do h ← `(List.Mem.tail _ $h)
    let pp ← if l.goal.isSome then `(m.1 _ $h) else `(m.2 _ $h)
    if l.goal.isSome then i := i+1 else j := j+1
    let t ← args l.op.arity fun x => `(by
      have z := $pp $x
      simp only [List.forall_mem_cons,forallNil,
        and_true,true_implies,and_imp,Sat,Fact.map,Obj.trueAt,Function.comp_def,
        Obj.eval,Equational.eval,Equational.eval_cons,Equational.eval_nil] at z
      exact z)
    fields := fields.push (← `(structInstField| $(mkIdent l.op.field):ident := $t))
  let sig := mkCIdent (cls ++ `sig)
  let th := mkCIdent (cls ++ `theory)
  let C := mkCIdent cls
  elabCommand (← `(abbrev $(mkIdent (cls ++ `ofObj)):ident (M : Obj $sig)
    (m : Universal.Models $th M) : $C M := { $fields:structInstField,* }))
  elabCommand (← `(theorem $(mkIdent (cls ++ `roundtrip)):ident {X : Type _} (c : $C X) :
    $(mkCIdent (cls ++ `ofObj)) ($(mkCIdent (cls ++ `toObj)) c)
      ($(mkCIdent (cls ++ `models)) c) = c := rfl))

private def generate (id : Ident) : CommandElabM Unit := do
  let cls ← resolveGlobalConstNoOverload id
  let (fs,rs,laws) ← liftTermElabM (readClass cls)
  withScope (fun s => {s with currNamespace := .anonymous}) do
    family (cls ++ `Func) fs
    family (cls ++ `Rel) rs
    let name := fun n => mkIdent (cls ++ n)
    let ref := fun n => mkCIdent (cls ++ n)
    elabCommand (← `(abbrev $(name `sig):ident : Signature :=
      ⟨$(ref `Func),$(ref `Rel)⟩))
    let sig := ref `sig
    let mut pos := #[]
    let mut neg := #[]
    for l in laws do
      let ps ← l.premises.mapM (encode cls)
      let n := num l.op.arity
      match l.goal with
      | some a =>
        let g ← encode cls a
        pos := pos.push (← `(Clause.mk $n [$ps,*] $g))
      | none => neg := neg.push (← `(Denial.mk $n [$ps,*]))
    elabCommand (← `(def $(name `laws):ident : List (Clause $sig) := [$pos,*]))
    elabCommand (← `(def $(name `denials):ident : List (Denial $sig) := [$neg,*]))
    elabCommand (← `(def $(name `theory):ident : Universal $sig :=
      ⟨fun t => t ∈ $(ref `laws),fun t => t ∈ $(ref `denials)⟩))
    let act ← reader (cls ++ `Func) fs (← `(A))
    let rel ← reader (cls ++ `Rel) rs (← `(Prop))
    let C := mkCIdent cls
    elabCommand (← `(abbrev $(name `toObj):ident {A : Type _} (c : $C A) : Obj $sig :=
      ⟨⟨A,Free.raw ⟨$act⟩⟩,$rel⟩))
    let p ← proof (laws.filter fun l => l.goal.isSome)
    let q ← proof (laws.filter fun l => l.goal.isNone)
    elabCommand (← `(theorem $(name `models):ident {A : Type _} (c : $C A) :
        Universal.Models $(ref `theory) ($(ref `toObj) c) := by
      constructor
      · change ∀ a ∈ $(ref `laws), Holds ($(ref `toObj) c) a
        unfold $(ref `laws)
        exact $p
      · change ∀ a ∈ $(ref `denials), Avoid ($(ref `toObj) c) a
        unfold $(ref `denials)
        exact $q))
    back cls fs rs laws

elab "derive_horn " id:ident : command => generate id
elab "horn " decl:command : command => do
  unless decl.raw.isOfKind ``Parser.Command.declaration &&
      decl.raw[1].isOfKind ``Parser.Command.structure &&
      decl.raw[1][0].isOfKind ``Parser.Command.classTk do
    throwError "expected a class declaration"
  let id : Ident := ⟨decl.raw[1][1][0]⟩
  elabCommand decl
  generate id
end Generate
end Equational.Horn
