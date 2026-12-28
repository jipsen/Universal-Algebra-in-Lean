import UniversalAlgebra.Finite.QuasiSearch
import Lean

namespace UniversalAlgebra.Quasi
open Birkhoff Search
universe u

def listTest {S : Nat → Type u} (L : List (Clause S)) (D : Table S) :
    Decidable (ModelsOf (fun c => c ∈ L) D.alg) := by
  exact @List.decidableBAll _ (Holds D.alg) D.clauseTest L

syntax "quasi_id " num " assuming " term " conclude " term : term
macro_rules
  | `(quasi_id $n:num assuming $p:term conclude $g:term) =>
      `(PositiveClause.mk $n $p $g)

syntax "quasi_class " ident " over " term " with_laws " term : command
open Lean in
macro_rules
  | `(quasi_class $id:ident over $sig:term with_laws $ls:term) => do
    let laws := mkIdent (id.getId ++ `laws)
    let theory := mkIdent (id.getId ++ `theory)
    let rel := mkIdent (id.getId ++ `relative)
    let check := mkIdent (id.getId ++ `check)
    let sub := mkIdent (id.getId ++ `subclasses)
    let complete := mkIdent (id.getId ++ `complete)
    let axioms := mkIdent (id.getId ++ `axiomatized)
    `(section
       def $laws : List (Clause $sig) := $ls
       def $theory : Clause $sig → Prop := fun c => c ∈ $laws
       def $id : ClassOf $sig := ModelsOf $theory
       abbrev $rel (A : Alg $sig) := Rel $theory A
       abbrev $sub := SubQ $theory
       def $check (D : Table $sig) : Decidable ($id D.alg) := listTest $laws D
       theorem $complete (c : Clause $sig) : Derivable $theory c ↔ Laws $id c :=
         completeness c
       theorem $axioms : ℚ $id = $id := (fixed _).mpr ⟨$theory,rfl⟩
      end)
end UniversalAlgebra.Quasi
