import UniversalAlgebra.Finite.FiniteSearch
import UniversalAlgebra.Quasivariety.Basic

namespace UniversalAlgebra.Search
open Quasi Birkhoff
universe u
variable {S : Nat → Type u}
namespace Table
variable (D : Table S)

def clauseTest (c : Clause S) : Decidable (Holds D.alg c) := by
  letI := D.eq
  unfold Holds Sat
  refine @Enum.all _ (D.el.tuples c.n) _ ?_
  intro r
  exact inferInstance

end Table
end UniversalAlgebra.Search
