import Equational.Variety.RelativeBasis
import Equational.Congruence.FiniteGeneration
namespace Equational.Subvariety
universe u
variable {S : Nat → Type u} {V : Variety S}
theorem finiteBasis_iff_pairs (W : Subvariety V) :
    W.FiniteBasis ↔ ∃ L, InvCon.ofPairs V.freeModel L = W.con := by
  have h := con_compact_iff.{u,u} W.con
  rw [left] at h
  exact h.symm.trans (InvCon.compact_iff.{u,u,u} W.con)
end Equational.Subvariety
