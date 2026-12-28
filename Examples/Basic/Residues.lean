import Examples.Basic.Transfers

/-!
# The kernel quotient of modular reduction

The source and target inherit their operations from `Examples.Transfers`.
This file constructs an actual quotient and computes with its operations.
-/

namespace Transfers
open UniversalAlgebra

local instance : SumMonoid Nat := SumMonoid.ofModel naturals
local instance {k : Nat} : SumMonoid (Fin (k+1)) := residues k

def modHom (k : Nat) : SumMonoid.Hom Nat (Fin (k+1)) :=
  SumMonoid.Hom.mk (reduce k) (map_zero := rfl)
    (map_plus := fun x y => Fin.ext (Nat.add_mod x y (k+1)))

def modulo (k : Nat) : SumMonoid.Con Nat := (modHom k).ker

theorem sameRemainder (k x y : Nat) :
    SumMonoid.mkQ (modulo k) x = SumMonoid.mkQ (modulo k) y ↔
      x % (k+1) = y % (k+1) := by
  rw [SumMonoid.mkQ_eq_mkQ]
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

def remainder (k : Nat) : SumMonoid.Hom (SumMonoid.Quotient (modulo k)) (Fin (k+1)) :=
  SumMonoid.lift (modulo k) (modHom k) (fun ⦃_ _⦄ h => h)

-- 17 + 24 represents 1 modulo 5. In the API k = 4 means modulus k+1 = 5.
#guard (remainder 4 (SumMonoid.plus (SumMonoid.mkQ (modulo 4) 17)
    (SumMonoid.mkQ (modulo 4) 24))).val == 1

example : SumMonoid.mkQ (modulo 4) 17 = SumMonoid.mkQ (modulo 4) 2 :=
  (sameRemainder 4 17 2).mpr rfl

theorem modOnto (k : Nat) (y : Fin (k+1)) : ∃ x, modHom k x = y :=
  ⟨y.val, Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩

noncomputable def residueIso (k : Nat) :
    Iso (modulo k).quotientModel (SumMonoid.toModel (residues k)) :=
  (modHom k).firstIso (modOnto k)

example (k x : Nat) : (residueIso k).hom (SumMonoid.mkQ (modulo k) x) = reduce k x := rfl

end Transfers
