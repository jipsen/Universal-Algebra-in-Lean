import UniversalAlgebra.Derive.Declaration
import UniversalAlgebra.Derive.Interpretation

namespace UniversalAlgebra.Horn
theorem allCons {X : Type} {P : X → Prop} {x : X} {l : List X}
    (h : P x) (t : ∀ a ∈ l, P a) : ∀ a ∈ x::l, P a := by
  intro a k
  rcases List.mem_cons.mp k with rfl|k
  · exact h
  · exact t a k

theorem forallNil {X : Type} (p : X → Prop) : (∀ x ∈ ([] : List X), p x) ↔ True := by simp
theorem existsCons {X : Type} (P : X → Prop) (x : X) (l : List X) :
    (∃ a ∈ x::l, P a) ↔ P x ∨ ∃ a ∈ l, P a := by simp
theorem existsNil {X : Type} (P : X → Prop) : (∃ a ∈ ([] : List X), P a) ↔ False := by simp

namespace Generate
open Lean Meta Elab Command Parser.Term Reflect ElabSupport

inductive Atomic where
  | eq (x y : Tree)
  | rel (field : Name) (args : Array Tree)
  deriving Inhabited
structure Rule where
  op : Op
  premises : Array Atomic
  goals : Array Atomic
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

def readClass (cls : Name) (multi : Bool) : MetaM (Array Op × Array Op × Array Rule) := do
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
          let mut goal := #[]
          if !t.isConstOf ``False then
            let mut rest := t.consumeMData
            while multi && rest.isAppOfArity ``Or 2 do
              goal := goal.push (← atom fs rs xs proj A rest.appFn!.appArg!)
              rest := rest.appArg!.consumeMData
            goal := goal.push (← atom fs rs xs proj A rest)
          return (op,Sum.inr (Rule.mk op ps goal))
        match kind with
        | .inl true => rs := rs.push (op,fn)
        | .inl false => fs := fs.push (op,fn)
        | .inr l => laws := laws.push l
      return (fs.map Prod.fst,rs.map Prod.fst,laws)

def expr (cls : Name) := encodeTerm (cls ++ `Func)

def proof (rs : Array Rule) (multi := false) : CommandElabM Lean.Term := do
  let mut p ← `(fun _ h => nomatch h)
  for r in rs.reverse do
    let args ← (Array.range r.premises.size).mapM fun i => do
      let mut h ← `(List.Mem.head _)
      for _ in [:i] do h ← `(List.Mem.tail _ $h)
      `(hyps _ $h)
    let rhs ← projectField r.op args
    if multi then
      p ← `(allCons (fun xs hyps => by
        simp only [existsCons,existsNil,or_false]
        exact $rhs) $p)
    else
      p ← `(allCons (fun xs hyps => $rhs) $p)
  return p
end Generate
end UniversalAlgebra.Horn
