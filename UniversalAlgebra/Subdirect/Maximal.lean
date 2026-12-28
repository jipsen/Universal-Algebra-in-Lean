import UniversalAlgebra.Variety.Basic
/-! A maximal-element principle for predicates closed under chain suprema.
The empty chain supplies bottom. We use the progressive-map argument,
without assuming that the choice of a successor is monotone. -/
namespace UniversalAlgebra.CompleteOrder
universe u
variable {α : Type u} [LE α] [CompleteOrder α]

def Chain (P : α → Prop) := ∀ x, P x → ∀ y, P y → x ≤ y ∨ y ≤ x
def supOf (P : α → Prop) := iSup (fun i : Subtype P => i.val)
theorem below_supOf {P : α → Prop} {x} (h : P x) : x ≤ supOf P :=
  le_iSup (fun i : Subtype P => i.val) ⟨x,h⟩

private inductive Stage (f : α → α) : α → Prop
  | next {x} : Stage f x → Stage f (f x)
  | limit (P : α → Prop) : Chain P → (∀ x, P x → Stage f x) → Stage f (supOf P)

variable {f : α → α}
private def Nice (f : α → α) (x : α) :=
  ∀ y, Stage f y → y ≤ x → ¬ x ≤ y → f y ≤ x

private theorem compareStage (inc : ∀ x, x ≤ f x) {x} (h : Nice f x)
    {y} (k : Stage f y) : y ≤ x ∨ f x ≤ y := by
  classical
  induction k with
  | @next y hy ih =>
    rcases ih with e|e
    · by_cases g : x ≤ y
      · rw [antisymm e g]
        exact .inr (refl _)
      · exact .inl (h y hy e g)
    · exact .inr (trans e (inc _))
  | limit P _ _ ih =>
    by_cases g : f x ≤ supOf P
    · exact .inr g
    · exact .inl (iSup_le fun i => (ih i.val i.property).resolve_right
        (fun e => g (trans e (below_supOf i.property))))

private theorem niceStage (inc : ∀ x, x ≤ f x) {x} (k : Stage f x) : Nice f x := by
  classical
  induction k with
  | @next x _ ih =>
    intro y hy _ ng
    have e := (compareStage inc ih hy).resolve_right ng
    by_cases g : x ≤ y
    · rw [antisymm e g]
      exact refl _
    · exact trans (ih y hy e g) (inc x)
  | limit P _ _ ih =>
    intro y hy _ ng
    apply Classical.byContradiction
    intro bad
    apply ng
    apply iSup_le
    intro i
    apply Classical.byContradiction
    intro ne
    have hi := ih i.val i.property
    have e := (compareStage inc hi hy).resolve_right (fun z => ne (trans (inc _) z))
    exact bad (trans (hi _ hy e ne) (below_supOf i.property))

theorem maximal (Q : α → Prop)
    (closed : ∀ P : α → Prop, Chain P → (∀ x, P x → Q x) → Q (supOf P)) :
    ∃ x, Q x ∧ ∀ y, Q y → x ≤ y → y ≤ x := by
  classical
  have step : ∀ x : α, ∃ y, x ≤ y ∧ (Q x → Q y) ∧
      (y ≤ x → ∀ z, Q z → x ≤ z → z ≤ x) := by
    intro x
    by_cases h : ∃ z, Q z ∧ x ≤ z ∧ ¬ z ≤ x
    · obtain ⟨z,hz,e,g⟩ := h
      exact ⟨z,e,fun _ => hz,fun k => False.elim (g k)⟩
    · exact ⟨x,refl _,id,fun _ z hz e => Classical.byContradiction
        fun g => h ⟨z,hz,e,g⟩⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp step
  have inc : ∀ x, x ≤ g x := fun x => (hg x).1
  have chain : Chain (Stage g) := by
    intro x hx y hy
    exact (compareStage inc (niceStage inc hx) hy).elim
      (fun e => .inr e) (fun e => .inl (trans (inc x) e))
  have ok : ∀ x, Stage g x → Q x := by
    intro x hx
    induction hx with
    | next _ ih => exact (hg _).2.1 ih
    | limit P c _ ih => exact closed P c ih
  let m := supOf (Stage g)
  have hm : Stage g m := .limit _ chain (fun _ h => h)
  exact ⟨m,ok m hm,(hg m).2.2 (below_supOf (Stage.next hm))⟩
end UniversalAlgebra.CompleteOrder
