import Examples.Basic.Bands

/-!
# Deriving an identity and separating two elements of a free band

The same proof yields a syntactic derivation, an equality in the free
algebra and a theorem in every band.
-/

namespace Bands.FreeExamples
open Band.Term
universe u v

variable {X : Type u} {A : Type v}

theorem shorten (x y : Band.Term X) :
    Band.Derives (mul (mul (mul x x) y) y) (mul x y) :=
  (Band.Derives.assoc (mul x x) y y).trans
    (Band.Derives.congr_mul (Band.Derives.idem x) (Band.Derives.idem y))

example (x y : Band.Term X) :
    Band.Entails (mul (mul (mul x x) y) y) (mul x y) :=
  Band.derives_iff_entails.mp (shorten x y)

example (x y : Band.Term X) :
    Band.Free.ofTerm (mul (mul (mul x x) y) y) = Band.Free.ofTerm (mul x y) :=
  Band.Free.ofTerm_eq.mpr (shorten x y)

-- A proof written entirely with the ordinary operations gives a derivation.
example (x y : Band.Term X) :
    Band.Derives (mul x (mul y (mul x y))) (mul x y) := by
  apply Band.complete
  intro A a ρ
  letI := a
  change Band.evalTerm ρ x * (Band.evalTerm ρ y *
    (Band.evalTerm ρ x * Band.evalTerm ρ y)) = Band.evalTerm ρ x * Band.evalTerm ρ y
  rw [← Semi.assoc, Band.idem]

example [Band A] (ρ : X → A) (x : X) :
    Band.Free.lift ρ (Band.Free.gen x) = ρ x := rfl

example [Band A] (ρ : X → A) (f : Band.Hom (Band.Free X) A)
    (h : ∀ x, f (Band.Free.gen x) = ρ x) :
    f = Band.Free.lift ρ := Band.Free.lift_unique ρ f h

-- In a left-zero band the first letter determines the value of a word.
theorem noComm :
    ¬ Band.Derives (mul (var false) (var true)) (mul (var true) (var false)) := by
  intro d
  letI := Band.ofModel (left Bool)
  have absurdity : false = true := Band.sound d (id : Bool → Bool)
  cases absurdity

example : Band.Free.gen false * Band.Free.gen true ≠
    Band.Free.gen true * Band.Free.gen false := by
  intro eq
  apply noComm
  apply Band.Free.ofTerm_eq.mp
  rw [Band.Free.ofTerm_mul, Band.Free.ofTerm_mul]
  exact eq

-- With no nullary symbols there need not be a closed term.
example (q : Band.Free Empty) : False := by
  letI := Band.ofModel (left Empty)
  exact Empty.elim (Band.Free.lift (id : Empty → Empty) q)

end Bands.FreeExamples
