import Mathlib.CategoryTheory.ConcreteCategory.Forget
import UniversalAlgebra.Morphism.Category

/-!
# Mathlib adapter for categories of algebras

Import this optional module in a mathlib project. The objects and morphisms
are exactly those of the core library. The concrete category instance supplies
mathlib's faithful forgetful functor to types.
-/

namespace UniversalAlgebra
open CategoryTheory

universe s u v
variable {S : Nat → Type s} {T : Theory S}

/-- The underlying function uniquely determines a homomorphism. -/
instance {A : Type u} {B : Type v} {a : Model T A} {b : Model T B} :
    FunLike (Hom a b) A B where
  coe := Hom.toFun
  coe_injective _ _ h := Hom.ext (congrFun h)

/-- Mathlib writes composition in diagrammatic order. -/
instance : CategoryTheory.Category.{u} (Algebra.{s,u} T) where
  Hom := Algebra.Hom
  id X := Hom.id X.model
  comp f g := Hom.comp g f
  id_comp f := Hom.comp_id f
  comp_id f := Hom.id_comp f
  assoc f g h := (Hom.comp_assoc h g f).symm

instance : ConcreteCategory (Algebra.{s,u} T) Algebra.Hom (CC := Algebra.carrier) where
  hom f := f
  ofHom f := f

namespace Algebra

/-- Give a homomorphism an explicit categorical arrow type. This makes
diagrammatic composition infer the objects even for unbundled carriers. -/
abbrev ofHom {A B : Type u} {a : Model T A} {b : Model T B}
    (f : UniversalAlgebra.Hom a b) :
    (⟨A, a⟩ : Algebra T) ⟶ (⟨B, b⟩ : Algebra T) := f

variable {X Y Z : Algebra.{s,u} T}

example : (forget (Algebra.{s,u} T)).Faithful := inferInstance

example {A B C : Type u} {a : Model T A} {b : Model T B} {c : Model T C}
    (f : UniversalAlgebra.Hom a b) (g : UniversalAlgebra.Hom b c) :
    ofHom f ≫ ofHom g = ofHom (g.comp f) := rfl

example (x : X) : (𝟙 X) x = x := rfl
example (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl

-- Mathlib’s coercions, the core CoeFun and the forgetful functor agree.
example (f : Hom X Y) : (f : X → Y) = DFunLike.coe f := by
  with_reducible_and_instances rfl

example (f : X ⟶ Y) : (forget (Algebra T)).map f = TypeCat.ofHom f.toFun := by
  with_reducible_and_instances rfl

example (f g : X ⟶ Y) (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.ext_apply h

end Algebra
end UniversalAlgebra
