import Examples.Basic.Transfers

/-!
# An additive commutative monoid by generators and relations

Impose x₀ + x₀ = x₁ on the free commutative monoid on the natural numbers.
Sending xᵢ to i + 1 respects this relation and separates 2x₁ from x₂.
This shows why local relations cannot be substituted like universal axioms.
-/

namespace Transfers.Presentation
open SumMonoid.Term

inductive R : SumMonoid.Term Nat → SumMonoid.Term Nat → Prop where
  | twice : R (plus (var 0) (var 0)) (var 1)

abbrev generator := SumMonoid.Presented.gen R

local instance : SumMonoid Nat := SumMonoid.ofModel naturals

theorem respects : SumMonoid.Presented.Respects R Nat.succ := by
  intro p q h
  cases h
  rfl

def weight : SumMonoid.Hom (SumMonoid.Presented R) Nat :=
  SumMonoid.Presented.lift R Nat.succ respects

-- The free extension evaluates words. It descends to the presented monoid.
#guard SumMonoid.Free.lift Nat.succ
  (SumMonoid.plus (SumMonoid.Free.gen 9) (SumMonoid.Free.gen 30)) == 41
#guard weight (SumMonoid.plus (generator 9) (generator 30)) == 41

example : SumMonoid.plus (generator 0) (generator 0) = generator 1 :=
  SumMonoid.Presented.rel R.twice

example : SumMonoid.plus (generator 1) (generator 1) ≠ generator 2 := by
  intro h
  have e : (4 : Nat) = 3 := congrArg weight.toFun h
  exact (by decide : (4 : Nat) ≠ 3) e

example (f : SumMonoid.Hom (SumMonoid.Presented R) Nat)
    (hf : ∀ i, f (generator i) = i + 1) : f = weight :=
  SumMonoid.Presented.lift_unique R Nat.succ respects f hf

-- Local consequence quantifies over assignments respecting R.
example : UniversalAlgebra.Presented.Entails SumMonoid.Law R
    (plus (var 0) (var 0)) (var 1) :=
  (UniversalAlgebra.Presented.ofTerm_eq_iff _ _ _ _).mp (SumMonoid.Presented.rel R.twice)

example : ¬ UniversalAlgebra.Presented.Entails SumMonoid.Law R
    (plus (var 1) (var 1)) (var 2) := by
  intro h
  have e : (4 : Nat) = 3 := h.inModel naturals Nat.succ respects
  exact (by decide : (4 : Nat) ≠ 3) e

end Transfers.Presentation
