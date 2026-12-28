import UniversalAlgebra.Logic.Consequence

/-!
# Algebras by generators and relations

The identities of `T` are universal. The additional relations `R` are
requirements on the chosen generators, so we impose them by an ordinary
congruence on the free algebra. A map out of the resulting algebra amounts
to a valuation satisfying these particular relations.
-/

namespace UniversalAlgebra
universe s u v
variable {S : Nat → Type s} {X : Type u} {A : Type v}
  {T : Theory S} {R : TermOn S X → TermOn S X → Prop}

namespace Presented

/-- Image of the defining pairs in the free algebra. -/
def pairs (T : Theory S) (R : TermOn S X → TermOn S X → Prop)
    (x y : Free T X) : Prop :=
  ∃ p q, R p q ∧ Free.ofTerm T p = x ∧ Free.ofTerm T q = y

/-- The least congruence identifying the defining pairs. -/
def congruence (T : Theory S) (R : TermOn S X → TermOn S X → Prop) :
    Congruence (Free.model T X) :=
  Congruence.generated (Free.model T X) (pairs T R)

theorem congruence_le_iff (R : TermOn S X → TermOn S X → Prop)
    (θ : Congruence (Free.model T X)) :
    (∀ ⦃x y⦄, (congruence T R).r x y → θ.r x y) ↔
      (∀ ⦃p q⦄, R p q → θ.r (Free.ofTerm T p) (Free.ofTerm T q)) := by
  unfold congruence
  rw [Congruence.generated_le_iff]
  constructor
  · exact fun h ⦃p q⦄ hr => h ⟨p, q, hr, rfl, rfl⟩
  · rintro h _ _ ⟨p, q, hr, rfl, rfl⟩
    exact h hr

end Presented

/-- The algebra on generators `X` with local defining relations `R` in theory `T`. -/
abbrev Presented (T : Theory S) (R : TermOn S X → TermOn S X → Prop) : Type (max s u) :=
  (Presented.congruence T R).Quotient

namespace Presented

def model (T : Theory S) (R : TermOn S X → TermOn S X → Prop) : Model T (Presented T R) :=
  (congruence T R).quotientModel

def algebra (T : Theory S) (R : TermOn S X → TermOn S X → Prop) : Algebra T :=
  ⟨Presented T R, model T R⟩

def ofTerm (T : Theory S) (R : TermOn S X → TermOn S X → Prop) (t : TermOn S X) :
    Presented T R :=
  (congruence T R).mkQ (Free.ofTerm T t)

def gen (T : Theory S) (R : TermOn S X → TermOn S X → Prop) (x : X) : Presented T R :=
  ofTerm T R (.var x)

@[simp] theorem eval_gen (T : Theory S) (R : TermOn S X → TermOn S X → Prop)
    (t : TermOn S X) :
    @TermOn.eval S X _ (model T R).ops (gen T R) t = ofTerm T R t :=
  (Free.hom_ofTerm (congruence T R).mkQ t).symm

theorem rel (T : Theory S) {p q : TermOn S X} (h : R p q) :
    ofTerm T R p = ofTerm T R q :=
  (congruence T R).mkQ_eq_mkQ.mpr
    ((congruence_le_iff R (congruence T R)).mp (fun ⦃_ _⦄ e => e) h)

/-- Satisfaction of the given pairs by one valuation. -/
def Respects (R : TermOn S X → TermOn S X → Prop) (a : Model T A) (ρ : X → A) : Prop :=
  ∀ ⦃p q⦄, R p q → @TermOn.eval S X A a.ops ρ p = @TermOn.eval S X A a.ops ρ q

theorem respects_gen (T : Theory S) (R : TermOn S X → TermOn S X → Prop) :
    Respects R (model T R) (gen T R) := by
  intro p q h
  rw [eval_gen, eval_gen]
  exact rel T h

/-- Evaluate representatives using a valuation that satisfies the defining pairs. -/
def lift (R : TermOn S X → TermOn S X → Prop) (a : Model T A)
    (ρ : X → A) (h : Respects R a ρ) : Hom (model T R) a :=
  (congruence T R).lift (Free.lift a ρ)
    ((congruence_le_iff R (Free.lift a ρ).ker).mpr h)

@[simp] theorem lift_ofTerm (R : TermOn S X → TermOn S X → Prop) (a : Model T A)
    (ρ : X → A) (h : Respects R a ρ) (t : TermOn S X) :
    lift R a ρ h (ofTerm T R t) = @TermOn.eval S X A a.ops ρ t := rfl

@[simp] theorem lift_gen (R : TermOn S X → TermOn S X → Prop) (a : Model T A)
    (ρ : X → A) (h : Respects R a ρ) (x : X) :
    lift R a ρ h (gen T R x) = ρ x := rfl

theorem hom_ext {a : Model T A} {f g : Hom (model T R) a}
    (h : ∀ x, f (gen T R x) = g (gen T R x)) : f = g :=
  (congruence T R).cancel_mkQ (Free.hom_ext h)

theorem lift_unique (R : TermOn S X → TermOn S X → Prop) (a : Model T A)
    (ρ : X → A) (h : Respects R a ρ) (f : Hom (model T R) a)
    (hf : ∀ x, f (gen T R x) = ρ x) : f = lift R a ρ h := hom_ext hf

theorem respects_iff_extends (R : TermOn S X → TermOn S X → Prop) (a : Model T A)
    (ρ : X → A) :
    Respects R a ρ ↔ ∃ f : Hom (model T R) a, ∀ x, f (gen T R x) = ρ x := by
  constructor
  · exact fun h => ⟨lift R a ρ h, lift_gen R a ρ h⟩
  · rintro ⟨f, hf⟩ p q hr
    have he := Free.lift_unique a ρ (f.comp (congruence T R).mkQ) hf
    have h : f.comp (congruence T R).mkQ (Free.ofTerm T p) =
        f.comp (congruence T R).mkQ (Free.ofTerm T q) := congrArg f.toFun (rel T hr)
    rw [he] at h
    exact h

/-- Local semantic consequence in the carrier universe containing the presentation. -/
def Entails (T : Theory S) (R : TermOn S X → TermOn S X → Prop)
    (p q : TermOn S X) : Prop :=
  ∀ {B : Type (max s u)} (b : Model T B) (ρ : X → B), Respects R b ρ →
    @TermOn.eval S X B b.ops ρ p = @TermOn.eval S X B b.ops ρ q

theorem ofTerm_eq_iff (T : Theory S) (R : TermOn S X → TermOn S X → Prop)
    (p q : TermOn S X) : ofTerm T R p = ofTerm T R q ↔ Entails T R p q := by
  constructor
  · exact fun h {_} a ρ hr => congrArg (lift R a ρ hr).toFun h
  · intro h
    simpa only [eval_gen] using h (model T R) (gen T R) (respects_gen T R)

/-- Equalities in the presentation therefore hold for satisfying valuations
in models of any size. -/
theorem Entails.inModel {p q : TermOn S X} (e : Entails T R p q) (a : Model T A)
    (ρ : X → A) (h : Respects R a ρ) :
    @TermOn.eval S X A a.ops ρ p = @TermOn.eval S X A a.ops ρ q :=
  congrArg (lift R a ρ h).toFun ((ofTerm_eq_iff T R p q).mpr e)

end Presented
end UniversalAlgebra
