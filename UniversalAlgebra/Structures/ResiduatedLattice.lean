import UniversalAlgebra.Derive.Generate

namespace UniversalAlgebra
universe u

/- Unital residuated lattices. The two residuals are ldiv x z = x ∖ z
and rdiv z y = z / y. Order is defined by meet. -/
equational class ResiduatedLattice (A : Type u) where
  meet : A → A → A
  join : A → A → A
  mul : A → A → A
  ldiv : A → A → A
  rdiv : A → A → A
  unit : A
  meet_idem (x : A) : meet x x = x
  join_idem (x : A) : join x x = x
  meet_comm (x y : A) : meet x y = meet y x
  join_comm (x y : A) : join x y = join y x
  meet_assoc (x y z : A) : meet (meet x y) z = meet x (meet y z)
  join_assoc (x y z : A) : join (join x y) z = join x (join y z)
  meet_absorb (x y : A) : meet x (join x y) = x
  join_absorb (x y : A) : join x (meet x y) = x
  mul_assoc (x y z : A) : mul (mul x y) z = mul x (mul y z)
  unit_mul (x : A) : mul unit x = x
  mul_unit (x : A) : mul x unit = x
  mul_mono₂ (x y z : A) : meet (mul x (meet y z)) (mul x z) = mul x (meet y z)
  mul_mono₁ (x y z : A) : meet (mul (meet x z) y) (mul z y) = mul (meet x z) y
  ldiv_mono (x y z : A) : meet (ldiv x (meet y z)) (ldiv x z) = ldiv x (meet y z)
  rdiv_mono (x y z : A) : meet (rdiv (meet x z) y) (rdiv z y) = rdiv (meet x z) y
  ldiv_unit (x y : A) : meet y (ldiv x (mul x y)) = y
  rdiv_unit (x y : A) : meet x (rdiv (mul x y) y) = x
  ldiv_eval (x z : A) : meet (mul x (ldiv x z)) z = mul x (ldiv x z)
  rdiv_eval (z y : A) : meet (mul (rdiv z y) y) z = mul (rdiv z y) y

namespace ResiduatedLattice
variable {A : Type u} [ResiduatedLattice A]
def le (a b : A) := meet a b = a

theorem trans {x y z : A} (p : le x y) (q : le y z) : le x z := by
  unfold le at *
  exact (congrArg (fun w => meet w z) p.symm).trans
    ((meet_assoc x y z).trans ((congrArg (meet x) q).trans p))

theorem left_adj (x y z : A) : le (mul x y) z ↔ le y (ldiv x z) := by
  constructor
  · intro h
    have g := ldiv_mono x (mul x y) z
    rw [show meet (mul x y) z = _ from h] at g
    exact trans (ldiv_unit x y) g
  · intro h
    have g := mul_mono₂ x y (ldiv x z)
    rw [show meet y (ldiv x z) = _ from h] at g
    exact trans g (ldiv_eval x z)

theorem right_adj (x y z : A) : le (mul x y) z ↔ le x (rdiv z y) := by
  constructor
  · intro h
    have g := rdiv_mono (mul x y) y z
    rw [show meet (mul x y) z = _ from h] at g
    exact trans (rdiv_unit x y) g
  · intro h
    have g := mul_mono₁ x y (rdiv z y)
    rw [show meet x (rdiv z y) = _ from h] at g
    exact trans g (rdiv_eval z y)

theorem residuation (x y z : A) : le y (ldiv x z) ↔ le x (rdiv z y) :=
  (left_adj x y z).symm.trans (right_adj x y z)
end ResiduatedLattice

namespace ResiduatedLattice
/-- The four equational conditions on one translation and its residual
are equivalent to adjunction. Apply to both translations of a monoid. -/
theorem adjunction_iff {A : Type u} (m : A → A → A)
    (idem : ∀ x, m x x = x) (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (f g : A → A) :
    (∀ x y, m (f x) y = f x ↔ m x (g y) = x) ↔
    (∀ x y, m (f (m x y)) (f y) = f (m x y)) ∧
    (∀ x y, m (g (m x y)) (g y) = g (m x y)) ∧
    (∀ x, m x (g (f x)) = x) ∧ (∀ y, m (f (g y)) y = f (g y)) := by
  have t {x y z} (p : m x y = x) (q : m y z = y) : m x z = x :=
    (congrArg (fun w => m w z) p.symm).trans
      ((assoc x y z).trans ((congrArg (m x) q).trans p))
  have lower (x y) : m (m x y) y = m x y := by rw [assoc,idem]
  constructor
  · intro a
    have u (x) := (a x (f x)).mp (idem _)
    have v (y) := (a (g y) y).mpr (idem _)
    exact ⟨fun x y => (a _ _).mpr (t (lower x y) (u y)),
      fun x y => (a _ _).mp (t (v _) (lower x y)),u,v⟩
  · rintro ⟨p,q,r,s⟩ x y
    constructor
    · intro h
      have k := q (f x) y
      rw [h] at k
      exact t (r x) k
    · intro h
      have k := p x (g y)
      rw [h] at k
      exact t k (s y)
end ResiduatedLattice
end UniversalAlgebra
