import UniversalAlgebra.Subdirect.Basic
import UniversalAlgebra.Malcev.Basic
namespace UniversalAlgebra
open CompleteOrder
universe u v
namespace Congruence
variable {S : Nat → Type u} {T : Theory S} {A : Type v} {a : Model T A}
variable {b c d : Congruence a} {x y : A}
theorem leftJoin (b c : Congruence a) : b ≤ b ⊔ c := (join_le.mp (refl _)).1
theorem rightJoin (b c : Congruence a) : c ≤ b ⊔ c := (join_le.mp (refl _)).2
theorem pair (h : b.r x y) (k : c.r x y) : (b ⊓ c).r x y := by
  rintro _ (rfl|rfl)
  · exact h
  · exact k
theorem split (h : (b ⊓ c).r x y) : b.r x y ∧ c.r x y :=
  ⟨h b (.inl rfl),h c (.inr rfl)⟩

/-- To reason along a join it suffices to propagate a predicate across either edge. -/
theorem along (h : (b ⊔ c).r x y) (P : A → Prop) (start : P x)
    (step : ∀ u v, P u → b.r u v ∨ c.r u v → P v) : P y := by
  let R := fun u v => b.r u v ∨ c.r u v
  have inc : b ⊔ c ≤ generated a R :=
    join_le.mpr ⟨fun _ _ e => subset_generated a R (.inl e),
      fun _ _ e => subset_generated a R (.inr e)⟩
  have zz := (malcev a R x y).mp (inc h)
  suffices (P x ↔ P y) from this.mp start
  clear h start
  induction zz with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | link e k =>
    rcases e with e|e
    · have g := k.respects b e
      exact ⟨fun p => step _ _ p (.inl g),fun p => step _ _ p (.inl (b.iseqv.symm g))⟩
    · have g := k.respects c e
      exact ⟨fun p => step _ _ p (.inr g),fun p => step _ _ p (.inr (c.iseqv.symm g))⟩

def Distributive (a : Model T A) :=
  ∀ α β γ : Congruence a, α ⊓ (β ⊔ γ) ≤ (α ⊓ β) ⊔ (α ⊓ γ)
def Modular (a : Model T A) :=
  ∀ α β γ : Congruence a, γ ≤ α → α ⊓ (β ⊔ γ) ≤ (α ⊓ β) ⊔ γ
end Congruence

namespace Conditions
open Congruence
variable {S : Nat → Type u} {T : Theory S} {X : Type} {A : Type u}
inductive Three | x | y | z
inductive Four | x | y | z | w
def tri (x y z : A) : Three → A
  | .x => x
  | .y => y
  | .z => z
def quad (x y z w : A) : Four → A
  | .x => x
  | .y => y
  | .z => z
  | .w => w
abbrev val (a : Model T A) (ρ : X → A) (t : TermOn S X) :=
  @TermOn.eval S X A a.ops ρ t

theorem compat (a : Model T A) (d : Congruence a) (t : TermOn S X)
    (ρ σ : X → A) (e : ∀ i, d.r (ρ i) (σ i)) : d.r (val a ρ t) (val a σ t) := by
  induction t with
  | var i => exact e i
  | app f ts ih => exact d.compatible f _ _ ih

/-- Identity after variable identification, tested on every model. -/
def test (T : Theory S) (P : ∀ {A : Type u}, (X → A) → Prop) :
    Congruence (Free.model T X) where
  r x y := ∀ {A : Type u} (a : Model T A) (ρ : X → A), P ρ →
    Free.lift a ρ x = Free.lift a ρ y
  iseqv := ⟨fun _ _ _ _ _ => rfl,fun e _ a ρ h => (e a ρ h).symm,
    fun e k _ a ρ h => (e a ρ h).trans (k a ρ h)⟩
  compatible f x y e _ a ρ h := by
    rw [(Free.lift a ρ).map_op,(Free.lift a ρ).map_op]
    exact congrArg _ (funext fun i => e i a ρ h)

/-- Two successive links per constructor. Repetitions allow either parity. -/
inductive Terms (good : TermOn S X → Prop) (even odd : TermOn S X → TermOn S X → Prop)
    (p : TermOn S X) : TermOn S X → Prop where
  | start : good p → Terms good even odd p p
  | step {r s t} : Terms good even odd p r → good s → good t →
      even r s → odd s t → Terms good even odd p t

theorem Terms.last {good : TermOn S X → Prop} {e o : TermOn S X → TermOn S X → Prop}
    {p q} (h : Terms good e o p q) : good q := by
  cases h with
  | start h => exact h
  | step _ _ h _ _ => exact h

/-- Extract syntactic terms with prescribed endpoints from a free-algebra path. -/
theorem extract {p q : TermOn S X} (α β γ : Congruence (Free.model T X))
    (h : (β ⊔ γ).r (Free.ofTerm T p) (Free.ofTerm T q))
    (hb : β ≤ α) (hc : γ ≤ α) :
    Terms (fun t => α.r (Free.ofTerm T p) (Free.ofTerm T t))
      (fun r s => β.r (Free.ofTerm T r) (Free.ofTerm T s))
      (fun r s => γ.r (Free.ofTerm T r) (Free.ofTerm T s)) p q := by
  let F := Free.ofTerm (X := X) T
  let P := Terms (fun t => α.r (F p) (F t))
    (fun r s => β.r (F r) (F s)) (fun r s => γ.r (F r) (F s)) p
  have k : ∀ t, F t = F q → P t := by
    apply along h (fun x => ∀ t, F t = x → P t)
    · intro t e
      have g : P p := .start (α.iseqv.refl _)
      have ht : α.r (F p) (F t) := e.symm ▸ α.iseqv.refl (F p)
      exact .step (s := t) g ht ht (show β.r (F p) (F t) by rw [e]; exact β.iseqv.refl _) (γ.iseqv.refl _)
    · intro x y hx e t ht
      obtain ⟨r,hr⟩ := Free.ofTerm_surjective T x
      have g := hx r hr
      change F r = x at hr
      subst x y
      rcases e with e|e
      · have k := α.iseqv.trans g.last (hb e)
        exact .step (s := t) g k k e (γ.iseqv.refl _)
      · exact .step (s := r) g g.last (α.iseqv.trans g.last (hc e)) (β.iseqv.refl _) e
  exact k q rfl
end Conditions
end UniversalAlgebra
namespace UniversalAlgebra.Conditions
open CompleteOrder Congruence
universe u
variable {S : Nat → Type u} {T : Theory S} {X : Type}
theorem weaken {α β γ : Congruence (Free.model T X)} {p q : TermOn S X}
    (h : ((α ⊓ β) ⊔ (α ⊓ γ)).r (Free.ofTerm T p) (Free.ofTerm T q)) :
    Terms (fun t => α.r (Free.ofTerm T p) (Free.ofTerm T t))
      (fun r s => β.r (Free.ofTerm T r) (Free.ofTerm T s))
      (fun r s => γ.r (Free.ofTerm T r) (Free.ofTerm T s)) p q := by
  have k := extract α (α ⊓ β) (α ⊓ γ) h
    (fun _ _ e => (split e).1) (fun _ _ e => (split e).1)
  clear h
  induction k with
  | start e => exact .start e
  | step _ g j e f ih => exact .step ih g j (split e).2 (split f).2

/-- Validity of p = q on all assignments satisfying P. -/
def Law (T : Theory S) (P : ∀ {A : Type u}, (X → A) → Prop) (p q : TermOn S X) :=
  ∀ {A : Type u} (a : Model T A) (ρ : X → A), P ρ → val a ρ p = val a ρ q

def Jonsson (T : Theory S) :=
  Terms (fun t => Law T (fun ρ : Three → _ => ρ .x = ρ .z) (.var .x) t)
    (Law T (fun ρ => ρ .x = ρ .y)) (Law T (fun ρ => ρ .y = ρ .z))
    (.var .x) (.var .z)

def Day (T : Theory S) :=
  Terms (fun t => Law T (fun ρ : Four → _ => ρ .x = ρ .w ∧ ρ .y = ρ .z) (.var .x) t)
    (Law T (fun ρ => ρ .x = ρ .y ∧ ρ .z = ρ .w)) (Law T (fun ρ => ρ .y = ρ .z))
    (.var .x) (.var .w)

def CD (T : Theory S) := ∀ {A : Type u} (a : Model T A), Distributive a
def CM (T : Theory S) := ∀ {A : Type u} (a : Model T A), Modular a

theorem jonsson_of_cd (h : CD T) : Jonsson T := by
  let α := test T (fun ρ : Three → _ => ρ .x = ρ .z)
  let β := test T (fun ρ : Three → _ => ρ .x = ρ .y)
  let γ := test T (fun ρ : Three → _ => ρ .y = ρ .z)
  let x := Free.gen T Three.x
  let y := Free.gen T Three.y
  let z := Free.gen T Three.z
  have e : α.r x z := fun {_} _ _ k => k
  have b : β.r x y := fun {_} _ _ k => k
  have c : γ.r y z := fun {_} _ _ k => k
  exact weaken (p := .var .x) (q := .var .z) (h _ α β γ
    (pair e ((β ⊔ γ).iseqv.trans (leftJoin β γ b) (rightJoin β γ c))))

theorem day_of_cm (h : CM T) : Day T := by
  let α := test T (fun ρ : Four → _ => ρ .x = ρ .w ∧ ρ .y = ρ .z)
  let β := test T (fun ρ : Four → _ => ρ .x = ρ .y ∧ ρ .z = ρ .w)
  let γ := test T (fun ρ : Four → _ => ρ .y = ρ .z)
  let x := Free.gen T Four.x
  let y := Free.gen T Four.y
  let z := Free.gen T Four.z
  let w := Free.gen T Four.w
  have e : α.r x w := fun {_} _ _ k => k.1
  have b : β.r x y := fun {_} _ _ k => k.1
  have c : γ.r y z := fun {_} _ _ k => k
  have d : β.r z w := fun {_} _ _ k => k.2
  have le : γ ≤ α := fun _ _ r {_} a ρ k => r a ρ k.2
  have path := (β ⊔ γ).iseqv.trans (leftJoin β γ b)
    ((β ⊔ γ).iseqv.trans (rightJoin β γ c) (leftJoin β γ d))
  have incl : (α ⊓ β) ⊔ γ ≤ (α ⊓ β) ⊔ (α ⊓ γ) :=
    join_le.mpr ⟨leftJoin _ _,fun _ _ g => rightJoin _ _ (pair (le g) g)⟩
  exact weaken (α := α) (β := β) (γ := γ) (p := .var .x) (q := .var .w) (incl (h _ α β γ le (pair (b := α) (c := β ⊔ γ) e path)))

theorem cd_of_jonsson (h : Jonsson T) : CD T := by
  intro A a α β γ x z e
  obtain ⟨hx,path⟩ := split e
  let d := (α ⊓ β) ⊔ (α ⊓ γ)
  let E := fun (p : TermOn S Three) y => val a (tri x y z) p
  have move (p : TermOn S Three)
      (good : Law T (fun ρ : Three → _ => ρ .x = ρ .z) (.var .x) p) :
      d.r (E p x) (E p z) := by
    have ax (y) : α.r x (E p y) := by
      have k := compat a α p (tri x y x) (tri x y z) (by
        intro i; cases i
        · exact α.iseqv.refl _
        · exact α.iseqv.refl _
        · exact hx)
      rw [← good a _ rfl] at k
      exact k
    have edge (b : Congruence a) {y w} (g : b.r y w) :
        (α ⊓ b).r (E p y) (E p w) := by
      apply pair (α.iseqv.trans (α.iseqv.symm (ax y)) (ax w))
      apply compat
      intro i
      cases i
      · exact b.iseqv.refl _
      · exact g
      · exact b.iseqv.refl _
    apply along path (fun y => d.r (E p x) (E p y)) (d.iseqv.refl _)
    intro y w k g
    apply d.iseqv.trans k
    exact g.elim (fun b => leftJoin _ _ (edge β b)) (fun c => rightJoin _ _ (edge γ c))
  unfold Jonsson at h
  suffices ∀ q, Terms (fun t => Law T (fun ρ : Three → _ => ρ .x = ρ .z) (.var .x) t)
      (Law T (fun ρ => ρ .x = ρ .y)) (Law T (fun ρ => ρ .y = ρ .z))
      (.var .x) q → d.r x (E q x) from this _ h
  intro q k
  induction k with
  | start => exact d.iseqv.refl _
  | @step r s t _ gs gt b c ih =>
    have v := move s gs
    have j : E r x = E s x := b a (tri x x z) rfl
    have l : E s z = E t z := c a (tri x z z) rfl
    rw [← j,l] at v
    exact d.iseqv.trans ih (d.iseqv.trans v (d.iseqv.symm (move t gt)))

theorem jonsson_iff : CD T ↔ Jonsson T := ⟨jonsson_of_cd,cd_of_jonsson⟩
end UniversalAlgebra.Conditions
