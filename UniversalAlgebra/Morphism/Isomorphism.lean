import UniversalAlgebra.Congruence.Quotient

/-!
# The first isomorphism theorem

The homomorphism out of the quotient is computed by `Hom.factor`.
Only the construction of its inverse from mere surjectivity uses choice.
-/

namespace UniversalAlgebra
universe s u v
variable {S : Nat → Type s} {T : Theory S} {A : Type u} {B : Type v}

/-- An isomorphism of two models of the same theory. -/
structure Iso (a : Model T A) (b : Model T B) where
  hom : Hom a b
  inv : Hom b a
  hom_inv_id : inv.comp hom = Hom.id a
  inv_hom_id : hom.comp inv = Hom.id b

variable {a : Model T A} {b : Model T B}

namespace Iso
variable (e : Iso a b)

def symm : Iso b a := ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩

@[simp] theorem inv_hom_apply (x : A) : e.inv (e.hom x) = x :=
  congrArg (fun k : Hom a a => k x) e.hom_inv_id

@[simp] theorem hom_inv_apply (y : B) : e.hom (e.inv y) = y :=
  congrArg (fun k : Hom b b => k y) e.inv_hom_id

/-- An inverse function to a homomorphism preserves every operation.
This version computes whenever the two maps are given explicitly. -/
def ofInverse (f : Hom a b) (g : B → A)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) : Iso a b where
  hom := f
  inv := {
    toFun := g
    map_op := by
      intro n op xs
      have h := f.map_op op (g ∘ xs)
      have he : f.toFun ∘ (g ∘ xs) = xs := funext fun i => right (xs i)
      rw [he] at h
      exact (congrArg g h.symm).trans (left _) }
  hom_inv_id := Hom.ext left
  inv_hom_id := Hom.ext right

/-- A bijective homomorphism is an isomorphism. -/
noncomputable def ofBijective (f : Hom a b)
    (inj : ∀ ⦃x y⦄, f x = f y → x = y) (onto : ∀ y, ∃ x, f x = y) : Iso a b :=
  ofInverse f (fun y => Classical.choose (onto y))
    (fun x => inj (Classical.choose_spec (onto (f x))))
    (fun y => Classical.choose_spec (onto y))

end Iso

namespace Hom
variable (f : Hom a b) (onto : ∀ y, ∃ x, f x = y)

/-- For an onto homomorphism, the quotient by its kernel is isomorphic
to the target, with the canonical factor as the forward map. -/
noncomputable def firstIso (onto : ∀ y, ∃ x, f x = y) : Iso f.ker.quotientModel b :=
  Iso.ofBijective f.factor f.factor_injective (f.factor_surjective onto)

@[simp] theorem firstIso_mkQ (x : A) :
    (f.firstIso onto).hom (f.ker.mkQ x) = f x := rfl

@[simp] theorem firstIso_inv_apply (x : A) :
    (f.firstIso onto).inv (f x) = f.ker.mkQ x :=
  (f.firstIso onto).inv_hom_apply (f.ker.mkQ x)

end Hom
end UniversalAlgebra
