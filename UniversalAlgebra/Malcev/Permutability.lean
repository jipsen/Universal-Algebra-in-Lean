import UniversalAlgebra.Malcev.TermConditions
namespace UniversalAlgebra.Conditions
universe u
variable {S : Nat → Type u} {T : Theory S} {A : Type u} {a : Model T A}

def alt (b c : Congruence a) (i : Nat) := if i % 2 = 0 then b else c
theorem flip (b c : Congruence a) (i) : alt b c (i+1) = alt c b i := by
  unfold alt
  split <;> split <;> first | rfl | omega

/-- n alternating edges. Only positions 0 through n are constrained. -/
def NPerm (T : Theory S) (n : Nat) :=
  ∀ {A : Type u} (a : Model T A) (b c : Congruence a) (x : Nat → A),
    (∀ i, i < n → (alt b c i).r (x i) (x (i+1))) →
    ∃ y : Nat → A, y 0 = x 0 ∧ y n = x n ∧
      ∀ i, i < n → (alt c b i).r (y i) (y (i+1))

/-- Endpoint equations surround the n-1 Hagemann–Mitschke operations. -/
def HM (T : Theory S) (n : Nat) :=
  ∃ p : Nat → TermOn S Three,
    (∀ {A : Type u} (a : Model T A) x z, val a (tri x x z) (p 0) = x) ∧
    (∀ {A : Type u} (a : Model T A) x z, val a (tri x z z) (p n) = z) ∧
    ∀ i, i < n → ∀ {A : Type u} (a : Model T A) x z,
      val a (tri x x z) (p i) = val a (tri x z z) (p (i+1))

def narrow (i j : Nat) : Three := if j < i then .x else if j = i then .y else .z

theorem narrow_eval (a : Model T A) (t : TermOn S Nat) (i : Nat) (x y z : A) :
    val a (tri x y z) (t.subst (TermOn.var ∘ narrow i)) =
      val a (tri x y z ∘ narrow i) t := by
  letI := a.ops
  exact TermOn.eval_subst _ _ _

theorem hm_of_nperm {n} (h : NPerm T n) : HM T n := by
  let B := test T (fun ρ : Nat → _ => ∀ j, j % 2 = 0 → ρ j = ρ (j+1))
  let C := test T (fun ρ : Nat → _ => ∀ j, j % 2 ≠ 0 → ρ j = ρ (j+1))
  let X : Nat → Free T Nat := Free.gen T
  have path : ∀ i, i < n → (alt B C i).r (X i) (X (i+1)) := by
    intro i _
    unfold alt
    by_cases e : i % 2 = 0
    · rw [ite_eq_left e]; exact fun {_} _ _ k => k i e
    · rw [ite_eq_right e]; exact fun {_} _ _ k => k i e
  obtain ⟨Y,first,last,edges⟩ := h _ B C X path
  obtain ⟨q,hq⟩ := Classical.skolem.mp (fun i => Free.ofTerm_surjective T (Y i))
  refine ⟨fun i => (q i).subst (TermOn.var ∘ narrow i),?_,?_,?_⟩
  · intro A a x z
    rw [narrow_eval]
    exact congrArg (Free.lift a (tri x x z ∘ narrow 0)).toFun ((hq 0).trans first)
  · intro A a x z
    rw [narrow_eval]
    have e := congrArg (Free.lift a (tri x z z ∘ narrow n)).toFun ((hq n).trans last)
    change val a (tri x z z ∘ narrow n) (q n) = tri x z z (narrow n n) at e
    simpa [narrow,tri] using e
  · intro i hi A a x z
    rw [narrow_eval,narrow_eval]
    let ρ := fun j : Nat => if j ≤ i then x else z
    have left : tri x x z ∘ narrow i = ρ := by
      funext j
      unfold Function.comp narrow ρ
      split <;> split <;> try split
      all_goals first | rfl | omega
    have right : tri x z z ∘ narrow (i+1) = ρ := by
      funext j
      unfold Function.comp narrow ρ
      split <;> split <;> try split
      all_goals first | rfl | omega
    rw [left,right]
    have constant (j : Nat) (ne : j ≠ i) : ρ j = ρ (j+1) := by
      unfold ρ
      split <;> split <;> first | rfl | omega
    have e := edges i hi
    rw [← hq,← hq] at e
    unfold alt at e
    by_cases g : i % 2 = 0
    · rw [ite_eq_left g] at e; exact e a ρ (fun j k => constant j (by omega))
    · rw [ite_eq_right g] at e; exact e a ρ (fun j k => constant j (by omega))

theorem nperm_of_hm {n} (h : HM T n) : NPerm T n := by
  obtain ⟨p,start,stop,link⟩ := h
  intro A a b c x path
  let y := fun i => val a (tri (x (i-1)) (x i) (x (min (i+1) n))) (p i)
  refine ⟨y,start a _ _,?_,?_⟩
  · unfold y
    rw [Nat.min_eq_right (by omega)]
    exact stop a _ _
  · intro i hi
    let d := alt c b i
    have prev : d.r (x (i-1)) (x i) := by
      cases i with
      | zero => exact d.iseqv.refl _
      | succ j =>
        unfold d
        rw [flip]
        exact path j (by omega)
    have next : d.r (x (i+1)) (x (min (i+1+1) n)) := by
      by_cases k : i+1 < n
      · rw [Nat.min_eq_left (by omega)]
        have g := path (i+1) k
        rwa [flip] at g
      · rw [show min (i+1+1) n = i+1 by omega]
        exact d.iseqv.refl _
    have l : d.r (y i) (val a (tri (x i) (x i) (x (i+1))) (p i)) := by
      unfold y
      rw [Nat.min_eq_left hi]
      apply compat
      intro j; cases j
      · exact prev
      · exact d.iseqv.refl _
      · exact d.iseqv.refl _
    rw [link i hi] at l
    apply d.iseqv.trans l
    unfold y
    apply compat
    intro j; cases j
    · exact d.iseqv.refl _
    · exact d.iseqv.refl _
    · exact next

theorem hm_iff (n : Nat) : NPerm T n ↔ HM T n := ⟨hm_of_nperm,nperm_of_hm⟩

def Malcev (T : Theory S) :=
  ∃ p : TermOn S Three, ∀ {A : Type u} (a : Model T A) x y,
    val a (tri x y y) p = x ∧ val a (tri x x y) p = y

def CP (T : Theory S) :=
  ∀ {A : Type u} (a : Model T A) (b c : Congruence a) (x y z : A),
    b.r x y → c.r y z → ∃ w, c.r x w ∧ b.r w z

theorem cp_iff_two : CP T ↔ NPerm T 2 := by
  constructor
  · intro h A a b c x e
    obtain ⟨w,g,k⟩ := h a b c (x 0) (x 1) (x 2) (e 0 (by decide)) (e 1 (by decide))
    refine ⟨(fun | 0 => x 0 | 1 => w | _ => x 2),rfl,rfl,?_⟩
    intro i hi
    cases i with
    | zero => exact g
    | succ i =>
      have : i = 0 := by omega
      subst i
      exact k
  · intro h A a b c x y z g k
    let X : Nat → A := fun | 0 => x | 1 => y | _ => z
    have e : ∀ i, i < 2 → (alt b c i).r (X i) (X (i+1)) := by
      intro i hi
      cases i with
      | zero => exact g
      | succ i =>
        have : i = 0 := by omega
        subst i
        exact k
    obtain ⟨Y,l,r,t⟩ := h a b c X e
    change Y 0 = x at l
    change Y 2 = z at r
    rw [← l,← r]
    exact ⟨Y 1,t 0 (by decide),t 1 (by decide)⟩

theorem malcev_iff : CP T ↔ Malcev T := by
  constructor
  · intro h
    obtain ⟨p,l,r,k⟩ := hm_of_nperm (cp_iff_two.mp h)
    exact ⟨p 1,fun {_} a x y =>
      ⟨(k 0 (by decide) a x y).symm.trans (l a x y),
       (k 1 (by decide) a x y).trans (r a x y)⟩⟩
  · rintro ⟨p,h⟩ A a b c x y z g k
    refine ⟨val a (tri x y z) p,?_,?_⟩
    · have e := compat a c p (tri x y y) (tri x y z) (by
        intro i; cases i
        · exact c.iseqv.refl _
        · exact c.iseqv.refl _
        · exact k)
      rwa [(h a x y).1] at e
    · have e := compat a b p (tri x y z) (tri y y z) (by
        intro i; cases i
        · exact g
        · exact b.iseqv.refl _
        · exact b.iseqv.refl _)
      rwa [(h a y z).2] at e
end UniversalAlgebra.Conditions

namespace UniversalAlgebra.Conditions
universe u
variable {S : Nat → Type u} {T : Theory S}

/-- Conventional indexing for n = k+2. Only p 0 through p k are used. -/
def HMChain (T : Theory S) (k : Nat) :=
  ∃ p : Nat → TermOn S Three,
    (∀ {A : Type u} (a : Model T A) x z, val a (tri x z z) (p 0) = x) ∧
    (∀ {A : Type u} (a : Model T A) x z, val a (tri x x z) (p k) = z) ∧
    ∀ i, i < k → ∀ {A : Type u} (a : Model T A) x z,
      val a (tri x x z) (p i) = val a (tri x z z) (p (i+1))

theorem hagemann_mitschke (k : Nat) : NPerm T (k+2) ↔ HMChain T k := by
  rw [hm_iff]
  constructor
  · rintro ⟨p,l,r,h⟩
    exact ⟨fun i => p (i+1),
      fun {_} a x z => (h 0 (by omega) a x z).symm.trans (l a x z),
      fun {_} a x z => (h (k+1) (by omega) a x z).trans (r a x z),
      fun i hi {_} a x z => h (i+1) (by omega) a x z⟩
  · rintro ⟨p,l,r,h⟩
    let q : Nat → TermOn S Three
      | 0 => .var .x
      | i+1 => if i ≤ k then p i else .var .z
    refine ⟨q,fun {_} _ _ _ => rfl,?_,?_⟩
    · intro A a x z
      change val a _ (if k+1 ≤ k then p (k+1) else .var .z) = _
      rw [ite_eq_right (by omega)]
      rfl
    · intro i hi A a x z
      cases i with
      | zero =>
        change x = val a (tri x z z) (if 0 ≤ k then p 0 else .var .z)
        rw [ite_eq_left (Nat.zero_le k)]
        exact (l a x z).symm
      | succ i =>
        simp only [q,ite_eq_left (show i ≤ k by omega)]
        by_cases e : i < k
        · rw [ite_eq_left (by omega)]
          exact h i e a x z
        · rw [ite_eq_right (by omega),show i = k by omega]
          exact r a x z
end UniversalAlgebra.Conditions
