import Equational.FiniteGeneration
import Equational.Maximal

namespace Equational
open CompleteOrder
universe s u v
namespace CompleteOrder
variable {α : Type u} [LE α] [CompleteOrder α]

private theorem finite_chain {P : α → Prop} (c : Chain P) (L : List (Subtype P)) :
    ∃ y : α, (y = ⊥ ∨ P y) ∧ ∀ i ∈ L, i.val ≤ y := by
  induction L with
  | nil => exact ⟨⊥,.inl rfl,by simp⟩
  | cons i L ih =>
    obtain ⟨y,hy,k⟩ := ih
    have h : y ≤ i.val ∨ (P y ∧ i.val ≤ y) := by
      rcases hy with rfl|e
      · exact .inl (bot_le _)
      · exact (c y e _ i.property).imp_right fun g => ⟨e,g⟩
    rcases h with h|⟨e,h⟩
    · refine ⟨_,.inr i.property,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|g
      · exact refl _
      · exact trans (k j g) h
    · refine ⟨_,.inr e,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|g
      · exact h
      · exact k j g

/-- Extend b maximally while avoiding a compact element p. -/
theorem maximal_avoiding {b p : α} (hp : Compact.{u,u} p) (ne : ¬ p ≤ b) :
    ∃ m, b ≤ m ∧ ¬ p ≤ m ∧ ∀ y, m ≤ y → ¬ y ≤ m → p ≤ y := by
  classical
  let Q := fun x => (x ≤ b ∨ b ≤ x) ∧ ¬ p ≤ x
  have closed : ∀ P, Chain P → (∀ x, P x → Q x) → Q (supOf P) := by
    intro P c h
    constructor
    · by_cases k : b ≤ supOf P
      · exact .inr k
      · exact .inl (iSup_le fun i => (h _ i.property).1.resolve_right
          fun e => k (trans e (below_supOf i.property)))
    · intro g
      obtain ⟨L,k⟩ := hp (fun i : Subtype P => i.val) g
      obtain ⟨y,hy,e⟩ := finite_chain c L
      rcases hy with rfl|hy
      · exact ne (trans (k _ e) (bot_le _))
      · exact (h y hy).2 (k _ e)
  obtain ⟨m,hm,k⟩ := maximal Q closed
  have bm := hm.1.elim (fun e => k b ⟨.inl (refl _),ne⟩ e) id
  exact ⟨m,bm,hm.2,fun y h g => Classical.byContradiction
    fun e => g (k y ⟨.inr (trans bm h),e⟩ h)⟩
end CompleteOrder

variable {S : Nat → Type s} {T : Theory S} {A : Type u} {a : Model T A}
namespace Congruence
/-- Complete meet irreducibility, including the empty meet test. -/
def CMI (θ : Congruence a) : Prop :=
  ∀ (P : Congruence a → Prop), infimum P = θ → P θ

theorem cmi_iff (θ : Congruence a) : θ.CMI ↔
    ∃ x y, ¬ θ.r x y ∧ ∀ d : Congruence a, θ ≤ d → ¬ d ≤ θ → d.r x y := by
  classical
  constructor
  · intro h
    let P := fun d : Congruence a => θ ≤ d ∧ ¬ d ≤ θ
    have k : ¬ infimum P ≤ θ := fun e =>
      (h P (antisymm e (greatest fun _ g => g.1))).2 (refl _)
    apply Classical.byContradiction
    intro bad
    apply k
    intro x y e
    exact Classical.byContradiction fun ne => bad ⟨x,y,ne,fun d g l => e d ⟨g,l⟩⟩
  · rintro ⟨x,y,ne,h⟩ P rfl
    apply Classical.byContradiction
    intro bad
    apply ne
    intro d hd
    exact h d (lower hd) (fun k => bad ((antisymm k (lower hd)) ▸ hd))

theorem separate (θ : Congruence a) {x y} (h : ¬ θ.r x y) :
    ∃ d : Congruence a, θ ≤ d ∧ d.CMI ∧ ¬ d.r x y := by
  obtain ⟨d,g,ne,k⟩ := maximal_avoiding (principal_compact (a := a) x y)
    (b := θ) (fun e => h (principal_le.mp e))
  have nd : ¬ d.r x y := fun e => ne (principal_le.mpr e)
  exact ⟨d,g,(cmi_iff d).mpr ⟨x,y,nd,fun c l r => principal_le.mp (k c l r)⟩,nd⟩

theorem meet_cmi (θ : Congruence a) :
    infimum (fun d : Congruence a => θ ≤ d ∧ d.CMI) = θ := by
  apply antisymm _ (greatest fun _ h => h.1)
  intro x y e
  apply Classical.byContradiction
  intro h
  obtain ⟨d,k,g,ne⟩ := θ.separate h
  exact ne (e d ⟨k,g⟩)
end Congruence

/-- SI excludes subsingleton algebras. -/
def SI (a : Model T A) := (⊥ : Congruence a).CMI

theorem si_iff_pair (a : Model T A) : SI a ↔
    ∃ x y : A, x ≠ y ∧ ∀ d : Congruence a, ¬ d ≤ ⊥ → d.r x y := by
  unfold SI
  rw [Congruence.cmi_iff]
  exact ⟨fun ⟨x,y,h,k⟩ => ⟨x,y,fun e => h (Congruence.bot_iff.mpr e),
    fun d => k d (bot_le d)⟩,fun ⟨x,y,h,k⟩ => ⟨x,y,
    fun e => h (Congruence.bot_iff.mp e), fun d _ => k d⟩⟩

theorem si_iff_monolith (a : Model T A) : SI a ↔
    ∃ m : Congruence a, ¬ m ≤ ⊥ ∧ ∀ d : Congruence a, ¬ d ≤ ⊥ → m ≤ d := by
  rw [si_iff_pair]
  constructor
  · rintro ⟨x,y,h,k⟩
    exact ⟨Congruence.principal a x y,
      fun e => h (Congruence.bot_iff.mp (Congruence.principal_le.mp e)),
      fun d g => Congruence.principal_le.mpr (k d g)⟩
  · rintro ⟨m,h,k⟩
    apply Classical.byContradiction
    intro bad
    apply h
    intro x y e
    apply Congruence.bot_iff.mpr
    exact Classical.byContradiction fun ne => bad ⟨x,y,ne,fun d g => k d g e⟩

namespace Congruence
variable (θ : Congruence a)

theorem quotient_si (h : θ.CMI) : SI θ.quotientModel := by
  obtain ⟨x,y,ne,k⟩ := (cmi_iff θ).mp h
  refine (si_iff_pair _).mpr ⟨θ.mkQ x,θ.mkQ y,fun e => ne (θ.mkQ_eq_mkQ.mp e),?_⟩
  intro d hd
  apply k (preimage θ.mkQ d)
  · intro u v e
    change d.r (θ.mkQ u) (θ.mkQ v)
    rw [θ.mkQ_eq_mkQ.mpr e]
    exact d.iseqv.refl _
  · intro g
    apply hd
    intro u v e
    obtain ⟨b,rfl⟩ := θ.mkQ_surjective u
    obtain ⟨c,rfl⟩ := θ.mkQ_surjective v
    exact bot_iff.mpr (θ.mkQ_eq_mkQ.mpr (g (x := b) (y := c) e))

/-- The homomorphism A/θ → A/d when θ ≤ d. -/
def factorTo {d : Congruence a} (h : θ ≤ d) : Hom θ.quotientModel d.quotientModel :=
  θ.lift d.mkQ (fun ⦃_ _⦄ e => d.mkQ_eq_mkQ.mpr (h e))

theorem quotient_si_iff : SI θ.quotientModel ↔ θ.CMI := by
  refine ⟨?_,θ.quotient_si⟩
  intro h
  obtain ⟨x,y,ne,k⟩ := (si_iff_pair _).mp h
  obtain ⟨b,rfl⟩ := θ.mkQ_surjective x
  obtain ⟨c,rfl⟩ := θ.mkQ_surjective y
  refine (cmi_iff θ).mpr ⟨b,c,fun e => ne (θ.mkQ_eq_mkQ.mpr e),?_⟩
  intro d hd g
  apply d.mkQ_eq_mkQ.mp
  apply k (θ.factorTo hd).ker
  intro l
  apply g
  intro u v e
  exact θ.mkQ_eq_mkQ.mp (bot_iff.mp (l (x := θ.mkQ u) (y := θ.mkQ v)
    (d.mkQ_eq_mkQ.mpr e)))
end Congruence
end Equational
