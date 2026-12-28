import UniversalAlgebra

/-!
# A lattice-ordered group in a purely equational signature

Left and right translations preserve meet and join. This example uses
two parents, a constant, an inverse, and three binary operations.
-/

namespace OrderedGroups
universe u v w

class GroupOps (A : Type u) where
  unit : A
  inv : A → A
  mul : A → A → A
  mul_assoc (x y z : A) : mul (mul x y) z = mul x (mul y z)
  unit_mul (x : A) : mul unit x = x
  mul_unit (x : A) : mul x unit = x
  inv_mul (x : A) : mul (inv x) x = unit
  mul_inv (x : A) : mul x (inv x) = unit

class LatticeOps (A : Type u) where
  meet : A → A → A
  join : A → A → A
  meet_assoc (x y z : A) : meet (meet x y) z = meet x (meet y z)
  join_assoc (x y z : A) : join (join x y) z = join x (join y z)
  meet_comm (x y : A) : meet x y = meet y x
  join_comm (x y : A) : join x y = join y x
  meet_absorb (x y : A) : meet x (join x y) = x
  join_absorb (x y : A) : join x (meet x y) = x

class LGroup (A : Type u) extends GroupOps A, LatticeOps A where
  mul_meet (x y z : A) : mul x (meet y z) = meet (mul x y) (mul x z)
  mul_join (x y z : A) : mul x (join y z) = join (mul x y) (mul x z)
  meet_mul (x y z : A) : mul (meet x y) z = meet (mul x z) (mul y z)
  join_mul (x y z : A) : mul (join x y) z = join (mul x z) (mul y z)

-- This line also derives the full presentation for both inherited signatures.
derive_equational LGroup

open GroupOps LatticeOps
variable {A : Type u} {B : Type v} {I : Type w} {X : I → Type u}

example [LGroup A] [LGroup B] (x y z : A × B) :
    mul (meet x y) z = meet (mul x z) (mul y z) := LGroup.meet_mul x y z

example [∀ i, LGroup (X i)] (x y : ∀ i, X i) (i : I) :
    inv (join x y) i = inv (join (x i) (y i)) := rfl

example [LGroup B] [∀ i, LGroup (X i)] : LGroup (B × (∀ i, X i)) := inferInstance

-- The reconstructed record has exactly the original operations.
example (c : LGroup A) : LGroup.ofModel (LGroup.toModel c) = c := rfl

end OrderedGroups
