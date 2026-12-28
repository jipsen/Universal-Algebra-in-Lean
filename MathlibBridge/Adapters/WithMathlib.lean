import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import UniversalAlgebra

/-! This module assumes a mathlib project. The ordinary package does not depend on mathlib. -/

universe u v w
namespace MathlibExample
equational class Band (A : Type u) extends Semigroup A where
  idem (x : A) : x * x = x

equational class MonBand (A : Type u) extends Band A, One A where
  l (x : A) : 1 * x = x
  r (x : A) : x * 1 = x

equational class EGroup (A : Type u) extends Semigroup A, One A, Inv A where
  left (x : A) : 1 * x = x
  right (x : A) : x * 1 = x
  inverse (x : A) : x⁻¹ * x = 1
  unit_inv : (1 : A)⁻¹ = 1

variable {A : Type u} {B : Type v} {I : Type w} {X : I → Type u}

example [Band A] [Band B] (x : A × B) : x * x = x := Band.idem x
example [∀ i, Band (X i)] (x : ∀ i, X i) : x * x = x := Band.idem x
example [Band B] [∀ i, Band (X i)] (x : B × (∀ i, X i)) : x * x = x := Band.idem x
example [∀ i, Band (X i)] (x y : ∀ i, X i) (i : I) : (x * y) i = x i * y i := rfl
example [EGroup A] [EGroup B] (x : A × B) : x⁻¹ * x = 1 := EGroup.inverse x
example [∀ i, EGroup (X i)] (x : ∀ i, X i) : x⁻¹ * x = 1 := EGroup.inverse x
end MathlibExample

-- Semigroup already has product instances. Generate only the theory and maps.
derive_theory Semigroup
example : UniversalAlgebra.Representation Semigroup.{u} Semigroup.Law :=
  Semigroup.representation

-- The generated structure and mathlib's product instance agree by reduction.
example {A : Type u} {B : Type v} [a : Semigroup A] [b : Semigroup B] :
    Semigroup.ofModel ((Semigroup.toModel a).prod (Semigroup.toModel b)) =
      (inferInstance : Semigroup (A × B)) := rfl

example {I : Type v} {X : I → Type u} [a : ∀ i, Semigroup (X i)] :
    Semigroup.ofModel (UniversalAlgebra.Model.pi fun i => Semigroup.toModel (a i)) =
      (inferInstance : Semigroup (∀ i, X i)) := rfl
