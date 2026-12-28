import UniversalAlgebra.Derive.Horn
namespace UniversalAlgebra.Horn
universe u
horn class Graph (A : Type u) where
  adj : A → A → Prop
  sym (x y : A) : adj x y → adj y x
  loop (x : A) : adj x x → False

horn class Group (A : Type u) where
  one : A
  mul : A → A → A
  inv : A → A
  assoc (x y z : A) : mul (mul x y) z = mul x (mul y z)
  left (x : A) : mul one x = x
  right (x : A) : mul x one = x
  cancel (x : A) : mul (inv x) x = one

horn class Pomonoid (A : Type u) where
  unit : A
  mul : A → A → A
  le : A → A → Prop
  assoc (x y z : A) : mul (mul x y) z = mul x (mul y z)
  left (x : A) : mul unit x = x
  right (x : A) : mul x unit = x
  refl (x : A) : le x x
  trans (x y z : A) : le x y → le y z → le x z
  antisymm (x y : A) : le x y → le y x → x = y
  monoL (x y z : A) : le x y → le (mul z x) (mul z y)
  monoR (x y z : A) : le x y → le (mul x z) (mul y z)

horn class ResiduatedPomonoid (A : Type u) extends Pomonoid A where
  ldiv : A → A → A
  rdiv : A → A → A
  l₁ (x y z : A) : le (mul x y) z → le y (ldiv x z)
  l₂ (x y z : A) : le y (ldiv x z) → le (mul x y) z
  r₁ (x y z : A) : le (mul x y) z → le x (rdiv z y)
  r₂ (x y z : A) : le x (rdiv z y) → le (mul x y) z
end UniversalAlgebra.Horn
