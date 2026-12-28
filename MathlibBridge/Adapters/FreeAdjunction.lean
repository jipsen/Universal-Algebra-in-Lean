import UniversalAlgebra.Logic.Consequence
import Adapters.MathlibCategory
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Free algebras as a left adjoint in mathlib

For a small signature, free algebras on types in universe `u` again have
carriers in universe `u`. The bijection restricts an algebra homomorphism to
the generators. Its inverse extends a function by evaluation.

For a generated class `Band`, open `CategoryTheory UniversalAlgebra` and try

```lean
example : Free.functor.{0} Band.Law ⊣ forget Band.Alg.{0} :=
  Free.adjunction Band.Law
example : (forget Band.Alg.{0}).IsRightAdjoint := inferInstance
```
-/

namespace UniversalAlgebra.Free
open CategoryTheory

universe u
variable {S : Nat → Type} (T : Theory S)

/-- The free-algebra functor on the category of types. -/
def functor : Type u ⥤ Algebra.{0,u} T where
  obj X := algebra T X
  map f := map T f
  map_id X := Free.map_id T X
  map_comp f g := Free.map_comp T g f

/-- Natural bijection between homomorphisms out of a free algebra and valuations. -/
def homEquiv (X : Type u) (A : Algebra.{0,u} T) :
    ((functor T).obj X ⟶ A) ≃ (X → A) where
  toFun f x := f (gen T x)
  invFun v := lift A.model v
  left_inv f := Free.hom_ext (fun x => lift_gen A.model (fun y => f (gen T y)) x)
  right_inv v := funext (fun x => lift_gen _ v x)

/-- The free functor is left adjoint to mathlib's forgetful functor. -/
def adjunction : functor.{u} T ⊣ forget (Algebra.{0,u} T) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X A => (homEquiv T X A).trans TypeCat.homEquiv.symm
    homEquiv_naturality_left_symm := fun f g => (Free.lift_comp_map _ g f).symm
    homEquiv_naturality_right := fun _ _ => rfl }

instance : (functor.{u} T).IsLeftAdjoint := (adjunction T).isLeftAdjoint
instance : (forget (Algebra.{0,u} T)).IsRightAdjoint := (adjunction T).isRightAdjoint

/-- The hom-set equivalence of the constructed adjunction is the original bijection. -/
theorem adjunction_homEquiv (X : Type u) (A : Algebra.{0,u} T) :
    (adjunction T).homEquiv X A = (homEquiv T X A).trans TypeCat.homEquiv.symm :=
  Equiv.ext (fun _ => rfl)

@[simp] theorem homEquiv_apply {X : Type u} {A : Algebra.{0,u} T}
    (f : (functor T).obj X ⟶ A) (x : X) :
    homEquiv T X A f x = f (gen T x) := rfl

@[simp] theorem homEquiv_symm_gen {X : Type u} {A : Algebra.{0,u} T}
    (v : X → A) (x : X) :
    (homEquiv T X A).symm v (gen T x) = v x :=
  lift_gen A.model v x

@[simp] theorem unit_apply {X : Type u} (x : X) :
    (adjunction T).unit.app X x = gen T x := rfl

@[simp] theorem counit_gen (A : Algebra.{0,u} T) (x : A) :
    (adjunction T).counit.app A (gen T x) = x :=
  lift_gen A.model id x

-- The registered adjunction can be found by ordinary mathlib instance search.
example : (functor.{u} T).IsLeftAdjoint := inferInstance
example : (forget (Algebra.{0,u} T)).IsRightAdjoint := inferInstance

example (X : Type u) (A : Algebra.{0,u} T) (v : X → A) (x : X) :
    ((adjunction T).homEquiv X A).symm (TypeCat.ofHom v) (gen T x) = v x := by
  rw [adjunction_homEquiv]
  exact homEquiv_symm_gen T v x

end UniversalAlgebra.Free
