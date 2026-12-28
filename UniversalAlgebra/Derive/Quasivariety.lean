import UniversalAlgebra.Finite.QuasiSearch
import UniversalAlgebra.Derive.Horn

namespace UniversalAlgebra.Quasi
open Birkhoff Search

def listTest {S : Nat → Type u} (L : List (Clause S)) (D : Table S) :
    Decidable (ModelsOf (fun c => c ∈ L) D.alg) := by
  exact @List.decidableBAll _ (Holds D.alg) D.clauseTest L

syntax "quasi_id " num " assuming " term " conclude " term : term
macro_rules
  | `(quasi_id $n:num assuming $p:term conclude $g:term) =>
      `(PositiveClause.mk $n $p $g)

open Lean Elab Command Parser.Term ElabSupport
open Horn.Generate

/-- The signature-based command and the reflected class share the same
finite checker, relative congruences, completeness and closure theorem. -/
private def declareTheory (base : Name) (id : Ident) (sig ls : Lean.Term) : CommandElabM Unit := do
  let laws := mkIdent (base ++ `laws)
  let theory := mkIdent (base ++ `theory)
  let rel := mkIdent (base ++ `relative)
  let check := mkIdent (base ++ `check)
  let sub := mkIdent (base ++ `subclasses)
  let complete := mkIdent (base ++ `complete)
  let axioms := mkIdent (base ++ `axiomatized)
  elabCommand (← `(section
     def $laws : List (Clause $sig) := $ls
     def $theory : Clause $sig → Prop := fun c => c ∈ $laws
     def $id : ClassOf $sig := ModelsOf $theory
     abbrev $rel (A : Alg $sig) := Rel $theory A
     abbrev $sub := SubQ $theory
     def $check (D : Table $sig) : Decidable ($id D.alg) := listTest $laws D
     theorem $complete (c : Clause $sig) : Derivable $theory c ↔ Laws $id c :=
       completeness c
     theorem $axioms : ℚ $id = $id := (fixed _).mpr ⟨$theory,rfl⟩
    end))

elab "quasivariety " id:ident " over " sig:term " with_laws " ls:term : command =>
  declareTheory id.getId id sig ls

-- Compatibility with the original explicit-signature command.
macro "quasi_class " id:ident " over " sig:term " with_laws " ls:term : command =>
  `(quasivariety $id over $sig with_laws $ls)

private def equation (cls : Name) : Atomic → CommandElabM Lean.Term
  | .eq x y => do
    let l ← expr cls x
    let r ← expr cls y
    `(($l,$r))
  | .rel .. => throwError "expected an equation in a quasiequational law"

private def generate (id : Ident) : CommandElabM Unit := do
  let cls ← resolveGlobalConstNoOverload id
  let (fs,rs,laws) ← liftTermElabM (readClass cls false)
  unless rs.isEmpty do
    throwError "quasiequational classes cannot declare relations. Use horn class"
  for l in laws do
    unless l.goals.size == 1 do
      throwError "{l.op.proj} must conclude an equation. Use horn class for denials"
  withScope (fun s => {s with currNamespace := .anonymous}) do
    let name := fun n => mkIdent (cls ++ n)
    let ref := fun n => mkCIdent (cls ++ n)
    let C := mkCIdent cls
    family (cls ++ `Func) fs
    elabCommand (← `(abbrev $(name `sig):ident := $(ref `Func)))
    let sig := ref `sig
    let cs ← laws.mapM fun l => do
      let ps ← l.premises.mapM (equation cls)
      let g ← equation cls l.goals[0]!
      `(PositiveClause.mk $(numeral l.op.arity) [$ps,*] $g)
    declareTheory cls (name `modelsOf) (← `($sig)) (← `([$cs,*]))
    let act ← reader (cls ++ `Func) fs (← `(A))
    elabCommand (← `(abbrev $(name `toAlg):ident {A : Type _} (c : $C A) :
        Algebra (Free.noLaws $sig) := ⟨A,Free.raw ⟨$act⟩⟩))
    let pr ← proof laws
    elabCommand (← `(theorem $(name `models):ident {A : Type _} (c : $C A) :
        Realizes $(ref `theory) ($(ref `toAlg) c) := by
      change ∀ a ∈ $(ref `laws), Holds ($(ref `toAlg) c) a
      unfold $(ref `laws)
      exact $pr))
    let mut fields := #[]
    for op in fs do
      let sym := mkCIdent (cls ++ `Func ++ op.field)
      let t ← abstractArgs op.arity fun x => `(@Ops.act _ _ M.model.ops _ $sym $x)
      fields := fields.push (← `(structInstField| $(mkIdent op.field):ident := $t))
    for l in laws, i in [:laws.size] do
      let mut h ← `(List.Mem.head _)
      for _ in [:i] do h ← `(List.Mem.tail _ $h)
      -- Normalize the clause and the target together, including reflexive goals.
      let t ← abstractArgs l.op.arity fun x => `(by
        have z := m _ $h $x
        simp only [List.forall_mem_cons,Horn.forallNil,and_true,true_implies,and_imp,
          Sat,UniversalAlgebra.eval,UniversalAlgebra.TermOn.eval,UniversalAlgebra.Term.var,
          UniversalAlgebra.Term.app,UniversalAlgebra.eval_cons,UniversalAlgebra.eval_nil] at z ⊢ <;> exact z)
      fields := fields.push (← `(structInstField| $(mkIdent l.op.field):ident := $t))
    elabCommand (← `(abbrev $(name `ofAlg):ident (M : Algebra (Free.noLaws $sig))
        (m : Realizes $(ref `theory) M) : $C M := { $fields:structInstField,* }))
    elabCommand (← `(theorem $(name `roundtrip):ident {A : Type _} (c : $C A) :
        $(ref `ofAlg) ($(ref `toAlg) c) ($(ref `models) c) = c := rfl))

elab "derive_quasiequational " id:ident : command => generate id
elab "quasiequational " decl:command : command => do
  unless decl.raw.isOfKind ``Parser.Command.declaration &&
      decl.raw[1].isOfKind ``Parser.Command.structure &&
      decl.raw[1][0].isOfKind ``Parser.Command.classTk do
    throwError "expected a class declaration"
  let id : Ident := ⟨decl.raw[1][1][0]⟩
  elabCommand decl
  generate id

end UniversalAlgebra.Quasi
