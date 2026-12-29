import UniversalAlgebra.Relative.RelativeJonsson

namespace UniversalAlgebra.Quasi
open Birkhoff CompleteOrder
universe u
variable {S : Nat → Type u} {T : Clause S → Prop} {c : Clause S} {A : Alg S}

abbrev EquationalPart (T : Clause S → Prop) := Id (ModelsOf T)

/-- Countably many variables, independently of the universe of the signature. -/
def omega (T : Clause S → Prop) : Alg S :=
  ⟨Free (EquationalPart T) Nat,Free.raw (Free.model (EquationalPart T) Nat).ops⟩

theorem omega_model (T : Clause S → Prop) : ModelsOf T (omega T) := by
  intro e t
  apply separated (K := ModelsOf T) _ (fun _ h => h e t)
  intro x y ne
  obtain ⟨p,rfl⟩ := Free.ofTerm_surjective (EquationalPart T) x
  obtain ⟨q,rfl⟩ := Free.ofTerm_surjective (EquationalPart T) y
  apply Classical.byContradiction
  intro bad
  apply ne
  apply (Free.ofTerm_eq (EquationalPart T)).mpr
  apply (kernel_iff (ModelsOf T) p q).mpr
  intro B b ρ
  let f := Free.lift (asModel (member_models b)) ρ
  exact Classical.byContradiction fun z => bad ⟨B,b,⟨f.toFun,f.map_op⟩,z⟩

def Unifies (T : Clause S → Prop) {n} (σ : Fin n → TermOn S Nat) (e : Eqn S n) :=
  Derives (EquationalPart T) (e.1.instantiate σ) (e.2.instantiate σ)

def Admissible (T : Clause S → Prop) (c : Clause S) :=
  ∀ σ : Fin c.n → TermOn S Nat,
    (∀ e ∈ c.premises, Unifies T σ e) → Unifies T σ c.goal

def Active (T : Clause S → Prop) (c : Clause S) :=
  ∃ σ : Fin c.n → TermOn S Nat, ∀ e ∈ c.premises, Unifies T σ e

abbrev reprMap (T : Clause S → Prop) : Algebra.Hom
    (⟨TermOn S Nat,Free.raw TermOn.ops⟩ : Alg S) (omega T) :=
  (Free.congruence (EquationalPart T) Nat).mkQ

theorem unifies_iff {n} (σ : Fin n → TermOn S Nat) (e : Eqn S n) :
    Unifies T σ e ↔ Sat (omega T) ((reprMap T).toFun ∘ σ) e := by
  unfold Sat
  have ev (t : Term S n) : (reprMap T) (t.instantiate σ) =
      valAt (omega T) ((reprMap T).toFun ∘ σ) t := (reprMap T).map_term σ t
  change _ ↔ valAt _ _ e.1 = valAt _ _ e.2
  rw [← ev,← ev]
  exact (Free.ofTerm_eq (EquationalPart T)).symm

theorem admissible_iff : Admissible T c ↔ Holds (omega T) c := by
  constructor
  · intro h ρ k
    obtain ⟨σ,rfl⟩ := liftTuple (reprMap T) (Free.congruence (EquationalPart T) Nat).mkQ_surjective ρ
    exact (unifies_iff _ _).mp (h σ fun e t => (unifies_iff _ _).mpr (k e t))
  · intro h σ k
    exact (unifies_iff _ _).mpr (h _ fun e t => (unifies_iff _ _).mp (k e t))

theorem active_iff : Active T c ↔
    ∃ ρ : Fin c.n → omega T, ∀ e ∈ c.premises, Sat (omega T) ρ e := by
  constructor
  · rintro ⟨σ,k⟩
    exact ⟨_,fun e t => (unifies_iff σ e).mp (k e t)⟩
  · rintro ⟨ρ,k⟩
    obtain ⟨σ,rfl⟩ := liftTuple (reprMap T) (Free.congruence (EquationalPart T) Nat).mkQ_surjective ρ
    exact ⟨σ,fun e t => (unifies_iff _ _).mpr (k e t)⟩

theorem passive {c : Clause S} (h : ¬ Active T c) : Admissible T c :=
  fun σ k => False.elim (h ⟨σ,k⟩)

theorem admissible_of_derivable (h : Derivable T c) : Admissible T c :=
  admissible_iff.mpr ((completeness c).mp h _ (omega_model T))

def StructurallyComplete (T : Clause S → Prop) := ∀ c, Admissible T c → Derivable T c
def AlmostStructurallyComplete (T : Clause S → Prop) := ∀ c, Active T c → Admissible T c → Derivable T c

def singleton (A : Alg S) : ClassOf S := fun B => B = A
def core (T : Clause S → Prop) : SubQ T :=
  SubQ.span (singleton (omega T)) (by rintro _ rfl; exact omega_model T)

theorem core_iff : (core T).members A ↔ ModelsOf (Admissible T) A := by
  constructor
  · intro h e k
    apply h e
    rintro _ rfl
    exact admissible_iff.mp k
  · intro h e k
    exact h e (admissible_iff.mpr (k _ rfl))

theorem core_eq (T : Clause S → Prop) : (core T).members = ℚ (singleton (omega T)) :=
  (generated _).symm

theorem sc_iff : StructurallyComplete T ↔ ModelsOf T = ℚ (singleton (omega T)) := by
  rw [← core_eq]
  constructor
  · intro h
    funext B
    exact propext ⟨fun b => core_iff.mpr fun e k => (completeness e).mp (h e k) B b,
      (core T).below B⟩
  · intro h e k
    apply (completeness e).mpr
    intro B b
    rw [h] at b
    exact core_iff.mp b e k

theorem sc_of_generators {K : ClassOf S} (gen : ModelsOf T = ℚ K) :
    StructurallyComplete T ↔ ∀ B, K B → (core T).members B := by
  constructor
  · intro s B b
    rw [core_eq,← sc_iff.mp s,gen,generated]
    exact fun _ l => l _ b
  · intro h e k
    apply (completeness e).mpr
    unfold consequence
    rw [gen,generated]
    exact fun B b => b e fun D d => core_iff.mp (h D d) e k

theorem sc_iff_rsi : StructurallyComplete T ↔ ∀ B, points T B → 𝕊 (ℙᵤ (singleton (omega T))) B := by
  constructor
  · intro s B b
    apply quasi_jonsson (T := T) (by rintro _ rfl; exact omega_model T) _ b.2
    rw [← sc_iff.mp s]
    exact b.1
  intro h e k
  apply (completeness e).mpr
  intro B b
  have sd : 𝕊𝔻 (points T) B := by rw [representation]; exact b
  apply separated (sub_product_iff.mp (sd_sub_product sd))
  intro D d
  obtain ⟨E,u,j,inj⟩ := h D d
  apply separated (K := ℙᵤ (singleton (omega T))) (fun x y n => ⟨E,u,j,mt (@inj x y) n⟩)
  apply ultraproduct
  rintro _ rfl
  exact admissible_iff.mp k


/-- The free generator has all and only the identities of the base class.
The fallback value for unused generators also works in a nullary context. -/
theorem omega_id (T : Clause S → Prop) :
    Id (singleton (omega T)) = EquationalPart T := by
  funext n l r
  apply propext
  constructor
  · intro h B b ρ
    let τ := fun i : Nat => if t : i < n then ρ ⟨i,t⟩ else valAt B ρ l
    let g := Free.lift (asModel (member_models b)) τ
    let f : Algebra.Hom (omega T) B := ⟨g.toFun,g.map_op⟩
    let σ : Fin n → omega T := fun i => Free.gen (EquationalPart T) i.val
    have k : f.toFun ∘ σ = ρ := by
      funext i
      change τ i.val = _
      simp [τ,i.isLt]
    have eq := congrArg f.toFun (h _ rfl σ)
    rw [f.map_term,f.map_term,k] at eq
    exact eq
  · intro h
    rintro _ rfl
    exact h _ (omega_model T)

theorem core_id (T : Clause S → Prop) : Id (core T).members = EquationalPart T := by
  funext n l r
  apply propext
  constructor
  · intro h
    rw [← omega_id]
    rintro _ rfl
    exact h _ (fun _ k => k _ rfl)
  · exact fun h B b => h B ((core T).below _ b)

theorem core_le_iff (U : SubQ T) : core T ≤ U ↔ Id U.members = EquationalPart T := by
  constructor
  · intro h
    funext n l r
    apply propext
    constructor
    · intro k
      rw [← core_id]
      exact fun B b => k B (h B b)
    · exact fun k B b => k B (U.below B b)
  · intro e
    apply SubQ.span_le.mpr
    rintro _ rfl
    apply U.closed
    have m := omega_model (Laws U.members)
    have p : ModelsOf (Laws U.members) = U.members :=
      funext fun B => propext ⟨U.closed B,fun b _ k => k _ b⟩
    have z : EquationalPart (Laws U.members) = EquationalPart T := by unfold EquationalPart; rw [p]; exact e
    have t : omega (Laws U.members) = omega T := by unfold omega; rw [z]
    rw [← t]
    exact m

theorem sc_iff_no_proper : StructurallyComplete T ↔
    ∀ U : SubQ T, Id U.members = EquationalPart T → U.members = ModelsOf T := by
  constructor
  · intro h U k
    funext B
    apply propext
    refine ⟨U.below B,fun b => (core_le_iff U).mpr k B ?_⟩
    rw [core_eq,← sc_iff.mp h]
    exact b
  · intro h
    rw [sc_iff,← core_eq]
    exact (h _ (core_id T)).symm

theorem sat_map {A B : Alg S} (f : Algebra.Hom A B) {n} {ρ : Fin n → A} {e : Eqn S n}
    (k : Sat A ρ e) : Sat B (f.toFun ∘ ρ) e := by
  unfold Sat
  rw [← f.map_term,← f.map_term]
  exact congrArg f.toFun k

theorem sat_prod {A B : Alg S} {n} (ρ : Fin n → A.prod B) (e : Eqn S n) :
    Sat (A.prod B) ρ e ↔ Sat A ((Algebra.fst A B).toFun ∘ ρ) e ∧
      Sat B ((Algebra.snd A B).toFun ∘ ρ) e := by
  refine ⟨fun k => ⟨sat_map _ k,sat_map _ k⟩,?_⟩
  intro h
  unfold Sat at *
  rw [← Hom.map_term,← Hom.map_term,← Hom.map_term,← Hom.map_term] at h
  exact Prod.ext h.1 h.2

theorem asc_iff : AlmostStructurallyComplete T ↔ ∀ B, ModelsOf T B → (core T).members (B.prod (omega T)) := by
  constructor
  · intro h B b
    apply core_iff.mpr
    intro e k ρ l
    have act : Active T e := active_iff.mpr
      ⟨_,fun t g => ((sat_prod ρ t).mp (l t g)).2⟩
    exact (sat_prod ρ _).mpr
      ⟨(completeness e).mp (h e act k) _ b _ fun t g => ((sat_prod ρ t).mp (l t g)).1,
       admissible_iff.mp k _ fun t g => ((sat_prod ρ t).mp (l t g)).2⟩
  intro h e act k
  obtain ⟨σ,g⟩ := active_iff.mp act
  apply (completeness e).mpr
  intro B b ρ l
  let τ : Fin e.n → B.prod (omega T) := fun i => (ρ i,σ i)
  exact ((sat_prod τ _).mp (core_iff.mp (h B b) e k τ fun t p =>
    (sat_prod τ t).mpr ⟨l t p,g t p⟩)).1

theorem StructurallyComplete.almost (s : StructurallyComplete T) : AlmostStructurallyComplete T := fun e _ => s e

theorem admissible_id {n} (l r : Term S n) :
    Admissible T ⟨n,[],l,r⟩ ↔ EquationalPart T n l r := by
  rw [admissible_iff,← omega_id]
  constructor
  · intro h
    rintro _ rfl ρ
    exact h ρ (by simp)
  · exact fun h ρ _ => h _ rfl ρ
end UniversalAlgebra.Quasi
