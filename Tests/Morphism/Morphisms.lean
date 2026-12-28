import Examples.Basic.Bands
import Tests.Basic.Products

/-! Class-facing tests of the generated API. -/

namespace Morphisms
open Bands
universe u v w

-- A different representation of morphisms can use the generated HomClass.
structure Translation (A : Type u) (B : Type v) [Band A] [Band B] where
  act : A → B
  preserves (x y : A) : act (x * y) = act x * act y

variable {A : Type u} {B : Type v} {D : Type w} [Band A] [Band B] [Band D]

instance : CoeFun (Translation A B) (fun _ => A → B) := ⟨Translation.act⟩
instance : Band.HomClass (Translation A B) A B :=
  Band.HomClass.mk (map_mul := fun f => f.preserves)

example {F : Type w} [CoeFun F (fun _ => A → B)] [Band.HomClass F A B]
    (f : F) (x y : A) : f (x * y) = f x * f y :=
  Band.HomClass.map_mul f x y

example (f : Translation A B) (x : A) : Band.HomClass.toHom f x = f x := rfl
example : Band.HomClass (Band.Hom A B) A B := inferInstance
example (f : Band.Hom A B) (g : Band.Hom B D) (x : A) : g.comp f x = g (f x) := rfl
example (f : Band.Hom A B) : (Band.Hom.id B).comp f = f := rfl

example (θ : Band.Con A) : Band (Band.Quotient θ) := inferInstance
example (θ : Band.Con A) : (Band.mkQ θ).ker = θ := Band.ker_mkQ θ
example (θ : Band.Con A) (x y : A) :
    Band.mkQ θ (x * y) = Band.mkQ θ x * Band.mkQ θ y := (Band.mkQ θ).map_mul x y
example (θ : Band.Con A) {x y u v : A} (h : θ.r x u) (k : θ.r y v) :
    θ.r (x * y) (u * v) := θ.compat_mul h k

example (R : A → A → Prop) (f : Band.Hom A B) (h : ∀ ⦃x y⦄, R x y → f x = f y) :
    Band.Hom (Band.Quotient (Band.Con.generated R)) B :=
  Band.lift (Band.Con.generated R) f ((UniversalAlgebra.Congruence.generated_le_iff R f.ker).mpr h)

section Category
variable {X Y Z : Band.Alg.{u}}
example (f : Band.category.Hom X Y) (g : Band.category.Hom Y Z) (x : X) :
    Band.category.comp g f x = g (f x) := rfl
example (f : Band.category.Hom X Y) (x y : X) : f (x * y) = f x * f y :=
  (Band.Alg.toHom f).map_mul x y
example (f : Band.Hom X Y) : Band.Alg.toHom (Band.Alg.ofHom f) = f := rfl
example (f : Band.category.Hom Z X) (g : Band.category.Hom Z Y) :
    (UniversalAlgebra.Algebra.fst X Y).comp (UniversalAlgebra.Algebra.pair f g) = f := rfl
end Category

end Morphisms

namespace ArityTests
open Tests

-- A congruence constructor needs no compatibility hypothesis for constants.
example {A : Type u} [Pointed A] (s : Setoid A) : Pointed.Con A := Pointed.Con.mk s

example {A : Type u} [Involutive A] (θ : Involutive.Con A) (x : A) :
    Involutive.mkQ θ (Involutive.star x) = Involutive.star (Involutive.mkQ θ x) :=
  (Involutive.mkQ θ).map_star x

example {A : Type u} [Involutive A] (θ : Involutive.Con A) :
    Involutive.mkQ θ UnitBand.e = UnitBand.e := (Involutive.mkQ θ).map_e

example {A : Type u} [Malcev A] (θ : Malcev.Con A) (x y z : A) :
    Malcev.mkQ θ (Malcev.p x y z) =
      Malcev.p (Malcev.mkQ θ x) (Malcev.mkQ θ y) (Malcev.mkQ θ z) :=
  (Malcev.mkQ θ).map_p x y z

-- No operations means no preservation hypotheses.
example {A B : Type u} [AtMostOne A] [AtMostOne B] (f : A → B) :
    AtMostOne.Hom A B := AtMostOne.Hom.mk f

end ArityTests
