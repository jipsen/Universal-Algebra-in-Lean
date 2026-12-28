import Examples.Basic.Bands

/-!
# A quotient of a product of bands

Let A and B be bands. On A × B identify pairs whose first coordinates
agree. The first projection induces an isomorphism onto A if B is inhabited.
The assumption matters because this library allows empty carriers.
-/

namespace Bands
universe u v
variable {A : Type u} {B : Type v} [Band A] [Band B]

/-- Multiplication is inherited from the parent class. The generator still
provides a named map_mul argument and a corresponding projection lemma. -/
def first (A : Type u) (B : Type v) [Band A] [Band B] : Band.Hom (A × B) A :=
  Band.Hom.mk Prod.fst (map_mul := fun _ _ => rfl)

example (x y : A × B) : first A B (x * y) = first A B x * first A B y :=
  (first A B).map_mul x y

def sameFirst (A : Type u) (B : Type v) [Band A] [Band B] : Band.Con (A × B) :=
  Band.Con.mk
    { r := fun x y => x.1 = y.1
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ }
    (compat_mul := by
      intro x y x' y' hx hy
      change x.1 = x'.1 at hx
      change y.1 = y'.1 at hy
      change x.1 * y.1 = x'.1 * y'.1
      rw [hx, hy])

theorem sameFirst_eq_ker : sameFirst A B = (first A B).ker :=
  UniversalAlgebra.Congruence.ext (fun _ _ => Iff.rfl)

example (x y : A × B) :
    Band.mkQ (sameFirst A B) x = Band.mkQ (sameFirst A B) y ↔ x.1 = y.1 :=
  Band.mkQ_eq_mkQ _

-- The lifted map is defined on equivalence classes.
def readFirst (A : Type u) (B : Type v) [Band A] [Band B] :
    Band.Hom (Band.Quotient (sameFirst A B)) A :=
  Band.lift (sameFirst A B) (first A B) (fun ⦃_ _⦄ h => h)

example (x : A × B) : readFirst A B (Band.mkQ (sameFirst A B) x) = x.1 := rfl

example (g : Band.Hom (Band.Quotient (sameFirst A B)) A)
    (commutes : g.comp (Band.mkQ (sameFirst A B)) = first A B) :
    g = readFirst A B :=
  Band.lift_unique (sameFirst A B) (first A B) (fun ⦃_ _⦄ h => h) g commutes

-- The algebra laws on the quotient are supplied automatically.
example (q : Band.Quotient (sameFirst A B)) : q * q = q := Band.idem q

-- A chosen b makes the first projection onto, even without an Inhabited instance.
noncomputable def firstIso (b : B) :
    UniversalAlgebra.Iso (first A B).ker.quotientModel (Band.toModel (inferInstance : Band A)) :=
  (first A B).firstIso (fun x => ⟨(x, b), rfl⟩)

-- We can also ask for the smallest congruence containing a relation.
def identify (x y : A) : Band.Con A :=
  Band.Con.generated (fun u v => u = x ∧ v = y)

example (x y : A) : Band.mkQ (identify x y) x = Band.mkQ (identify x y) y :=
  (Band.mkQ_eq_mkQ _).mpr (UniversalAlgebra.Congruence.subset_generated
    (Band.toModel (inferInstance : Band A)) (fun u v => u = x ∧ v = y) ⟨rfl, rfl⟩)

-- The same maps are morphisms of the bundled category.
example {X Y : Band.Alg} (f : UniversalAlgebra.Algebra.Hom X Y) :
    Band.Alg.ofHom (Band.Alg.toHom f) = f := rfl

example {D E : Type u} [Band D] [Band E] (f : Band.Hom D E) :
    Band.category.Hom (Band.of D) (Band.of E) := f

end Bands
