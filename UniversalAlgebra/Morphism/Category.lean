import UniversalAlgebra.Morphism.Hom

/-!
# The category of algebras of an equational theory

Objects carry their own operations, so distinct structures on the same type
remain distinct objects. The category fixes a carrier universe. The individual
homomorphisms and products below can also span different universes.
-/

namespace UniversalAlgebra
universe s u v w i

/-- Category data and laws using function order for composition.
The optional mathlib adapter uses the same objects and homomorphisms. -/
structure AlgebraCategory (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A model of a fixed theory together with its carrier. -/
structure Algebra {S : Nat → Type s} (T : Theory S) where
  carrier : Type u
  model : Model T carrier

namespace Algebra
variable {S : Nat → Type s} {T : Theory S}

instance : CoeSort (Algebra.{s,u} T) (Type u) := ⟨Algebra.carrier⟩

/-- Arrows are ordinary operation-preserving functions between the two models. -/
abbrev Hom (X : Algebra.{s,u} T) (Y : Algebra.{s,v} T) :=
  UniversalAlgebra.Hom X.model Y.model

/-- The category of all models of the theory in the specified carrier universe. -/
abbrev category (T : Theory S) : AlgebraCategory.{max s (u+1), u} (Algebra.{s,u} T) where
  Hom := Hom
  id X := UniversalAlgebra.Hom.id X.model
  comp := UniversalAlgebra.Hom.comp
  id_comp := UniversalAlgebra.Hom.id_comp
  comp_id := UniversalAlgebra.Hom.comp_id
  comp_assoc := UniversalAlgebra.Hom.comp_assoc

section Binary
variable {X : Algebra.{s,u} T} {Y : Algebra.{s,v} T} {Z : Algebra.{s,w} T}

def prod (X : Algebra.{s,u} T) (Y : Algebra.{s,v} T) : Algebra.{s,max u v} T :=
  ⟨X × Y, X.model.prod Y.model⟩

def fst (X : Algebra.{s,u} T) (Y : Algebra.{s,v} T) : Hom (X.prod Y) X :=
  ⟨Prod.fst, fun {_} _ _ => rfl⟩

def snd (X : Algebra.{s,u} T) (Y : Algebra.{s,v} T) : Hom (X.prod Y) Y :=
  ⟨Prod.snd, fun {_} _ _ => rfl⟩

def pair (f : Hom Z X) (g : Hom Z Y) : Hom Z (X.prod Y) :=
  ⟨fun z => (f z, g z), fun {_} op xs => Prod.ext (f.map_op op xs) (g.map_op op xs)⟩

@[simp] theorem fst_pair (f : Hom Z X) (g : Hom Z Y) :
    (fst X Y).comp (pair f g) = f := rfl

@[simp] theorem snd_pair (f : Hom Z X) (g : Hom Z Y) :
    (snd X Y).comp (pair f g) = g := rfl

/-- A map into the product is uniquely determined by its two projections. -/
theorem pair_unique {f : Hom Z X} {g : Hom Z Y} (h : Hom Z (X.prod Y))
    (hf : (fst X Y).comp h = f) (hg : (snd X Y).comp h = g) :
    h = pair f g := by
  subst f g
  rfl
end Binary

section Indexed
variable {I : Type i} {X : I → Algebra.{s,u} T} {Z : Algebra.{s,v} T}

def pi (X : I → Algebra.{s,u} T) : Algebra.{s,max u i} T :=
  ⟨∀ j, X j, Model.pi fun j => (X j).model⟩

def proj (X : I → Algebra.{s,u} T) (j : I) : Hom (pi X) (X j) :=
  ⟨fun x => x j, fun {_} _ _ => rfl⟩

def lift (f : ∀ j, Hom Z (X j)) : Hom Z (pi X) :=
  ⟨fun z j => f j z, fun {_} op xs => funext fun j => (f j).map_op op xs⟩

@[simp] theorem proj_lift (f : ∀ j, Hom Z (X j)) (j : I) :
    (proj X j).comp (lift f) = f j := rfl

/-- Universal property of the indexed product, including the empty family. -/
theorem lift_unique (f : ∀ j, Hom Z (X j)) (h : Hom Z (pi X))
    (hf : ∀ j, (proj X j).comp h = f j) : h = lift f := by
  apply UniversalAlgebra.Hom.ext
  intro z
  funext j
  exact congrArg (fun k : Hom Z (X j) => k z) (hf j)
end Indexed

end Algebra
end UniversalAlgebra
