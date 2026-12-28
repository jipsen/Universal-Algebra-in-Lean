import UniversalAlgebra.Universal.Representation
import UniversalAlgebra.Derive.Clauses

namespace UniversalAlgebra.Horn.Generate
open Lean Meta Elab Command Parser.Term Reflect ElabSupport

private def encode (cls : Name) : Atomic → CommandElabM Lean.Term
  | .eq x y => do
    let l ← expr cls x
    let r ← expr cls y
    `(Fact.eq $l $r)
  | .rel p args => do
    let v ← tuple (← args.mapM (expr cls))
    `(Fact.rel $(mkCIdent (cls ++ `Rel ++ p)) $v)

private def back (cls : Name) (fs rs : Array Op) (laws : Array Rule) (multi := false) : CommandElabM Unit := do
  let mut fields ← operationFields (cls ++ `Func) fs (← `(M.act))
  for op in rs do
    let sym := mkCIdent (cls ++ `Rel ++ op.field)
    let t ← abstractArgs op.arity fun x => `(M.rel $sym $x)
    fields := fields.push (← `(structInstField| $(mkIdent op.field):ident := $t))
  let mut i := 0
  let mut j := 0
  for l in laws do
    let mut h ← `(List.Mem.head _)
    let k := if multi || !l.goals.isEmpty then i else j
    for _ in [:k] do h ← `(List.Mem.tail _ $h)
    let pp ← if multi then `(m _ $h) else if !l.goals.isEmpty then `(m.1 _ $h) else `(m.2 _ $h)
    if multi || !l.goals.isEmpty then i := i+1 else j := j+1
    let t ← abstractArgs l.op.arity fun x => `(by
      have z := $pp $x
      simp only [UC.At,existsCons,existsNil,or_false,List.forall_mem_cons,forallNil,
        and_true,true_implies,and_imp,Sat,Fact.map,Obj.trueAt,Function.comp_def,
        Obj.eval,UniversalAlgebra.eval, UniversalAlgebra.TermOn.eval, UniversalAlgebra.Term.var, UniversalAlgebra.Term.app,UniversalAlgebra.eval_cons,UniversalAlgebra.eval_nil] at z
      exact z)
    fields := fields.push (← `(structInstField| $(mkIdent l.op.field):ident := $t))
  let sig := mkCIdent (cls ++ `sig)
  let th := mkCIdent (cls ++ `theory)
  let C := mkCIdent cls
  let cond ← if multi then `(UC.Models $th M) else `(Universal.Models $th M)
  elabCommand (← `(abbrev $(mkIdent (cls ++ `ofObj)):ident (M : Obj $sig)
    (m : $cond) : $C M := { $fields:structInstField,* }))
  elabCommand (← `(theorem $(mkIdent (cls ++ `roundtrip)):ident {X : Type _} (c : $C X) :
    $(mkCIdent (cls ++ `ofObj)) ($(mkCIdent (cls ++ `toObj)) c)
      ($(mkCIdent (cls ++ `models)) c) = c := rfl))

private def generate (id : Ident) (multi := false) : CommandElabM Unit := do
  let cls ← resolveGlobalConstNoOverload id
  let (fs,rs,laws) ← liftTermElabM (readClass cls multi)
  withScope (fun s => {s with currNamespace := .anonymous}) do
    family (cls ++ `Func) fs
    family (cls ++ `Rel) rs
    let name := fun n => mkIdent (cls ++ n)
    let ref := fun n => mkCIdent (cls ++ n)
    elabCommand (← `(abbrev $(name `sig):ident : Signature :=
      ⟨$(ref `Func),$(ref `Rel)⟩))
    let sig := ref `sig
    let act ← reader (cls ++ `Func) fs (← `(A))
    let rel ← reader (cls ++ `Rel) rs (← `(Prop))
    let C := mkCIdent cls
    elabCommand (← `(abbrev $(name `toObj):ident {A : Type _} (c : $C A) : Obj $sig :=
      ⟨⟨A,Free.raw ⟨$act⟩⟩,$rel⟩))
    if multi then
      let cs ← laws.mapM fun l => do
        let ps ← l.premises.mapM (encode cls)
        let gs ← l.goals.mapM (encode cls)
        `(UniversalClause.mk $(numeral l.op.arity) [$ps,*] [$gs,*])
      elabCommand (← `(def $(name `laws):ident : List (UniversalClause $sig) := [$cs,*]))
      elabCommand (← `(def $(name `theory):ident : UC.Theory $sig :=
        fun t => t ∈ $(ref `laws)))
      let pr ← proof laws true
      elabCommand (← `(theorem $(name `models):ident {A : Type _} (c : $C A) :
          UC.Models $(ref `theory) ($(ref `toObj) c) := by
        change ∀ a ∈ $(ref `laws), UC.Holds ($(ref `toObj) c) a
        unfold $(ref `laws)
        exact $pr))
      elabCommand (← `(theorem $(name `universal_fixed):ident :
          𝕌 (UC.Models $(ref `theory) : ClassOf.{0,0,0} $sig) = UC.Models $(ref `theory) :=
        (UC.fixed.{0,0,0} _).mpr ⟨_,rfl⟩))
      back cls fs rs laws true
      return
    let mut pos := #[]
    let mut neg := #[]
    for l in laws do
      let ps ← l.premises.mapM (encode cls)
      let n := numeral l.op.arity
      match l.goals[0]? with
      | some a =>
        let g ← encode cls a
        pos := pos.push (← `(PositiveClause.mk $n [$ps,*] $g))
      | none => neg := neg.push (← `(Denial.mk $n [$ps,*]))
    elabCommand (← `(def $(name `laws):ident : List (Clause $sig) := [$pos,*]))
    elabCommand (← `(def $(name `denials):ident : List (Denial $sig) := [$neg,*]))
    elabCommand (← `(def $(name `theory):ident : Universal $sig :=
      ⟨fun t => t ∈ $(ref `laws),fun t => t ∈ $(ref `denials)⟩))
    let p ← proof (laws.filter fun l => !l.goals.isEmpty)
    let q ← proof (laws.filter fun l => l.goals.isEmpty)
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

elab "derive_universal " id:ident : command => generate id true
elab "universal " decl:command : command => do
  generate (← declareClass decl) true

elab "derive_horn " id:ident : command => generate id
elab "horn " decl:command : command => do
  generate (← declareClass decl)
end UniversalAlgebra.Horn.Generate
