import Adapters.FreeAdjunction
import UniversalAlgebra
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Generated algebras in mathlib's category theory
The category and forgetful functor are inferred for a fresh declaration.
-/

namespace CategoryExamples
open CategoryTheory

equational class Band (A : Type u) extends Semigroup A where
  idem (x : A) : x * x = x

universe u
variable {X Y Z : Band.Alg.{u}}

example : Category Band.Alg.{u} := inferInstance
example : (forget Band.Alg.{u}).Faithful := inferInstance

example (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl
example (f : X ⟶ Y) (x y : X) : f (x * y) = f x * f y :=
  (Band.Alg.toHom f).map_mul x y

variable {A B : Type u} [Band A] [Band B]

example (f : Band.Hom A B) : Band.of A ⟶ Band.of B := f

example (θ : Band.Con A) : Band.of A ⟶ Band.of (Band.Quotient θ) := Band.mkQ θ

example (θ : Band.Con A) (f : Band.Hom A B)
    (h : ∀ ⦃x y⦄, θ.r x y → f x = f y) :
    UniversalAlgebra.Algebra.ofHom (Band.mkQ θ) ≫ UniversalAlgebra.Algebra.ofHom (Band.lift θ f h) =
      UniversalAlgebra.Algebra.ofHom f := Band.lift_comp_mkQ θ f h

example : UniversalAlgebra.Free.functor.{u} Band.Law ⊣ forget Band.Alg.{u} :=
  UniversalAlgebra.Free.adjunction Band.Law

example : (forget Band.Alg.{u}).IsRightAdjoint := inferInstance

example (D : Band.Alg.{0}) (ρ : Nat → D) :
    ((UniversalAlgebra.Free.adjunction Band.Law).homEquiv Nat D).symm (TypeCat.ofHom ρ)
      (Band.Free.gen 19) = ρ 19 := rfl

end CategoryExamples
