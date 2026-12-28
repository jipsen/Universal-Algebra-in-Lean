import UniversalAlgebra.Quasivariety.QuasiTheory

namespace UniversalAlgebra.Quasi
open Birkhoff CompleteOrder
universe u v
variable {S : Nat → Type u} {T : Clause S → Prop} {I : Type v}

def unionWith (T : Clause S → Prop) (f : I → Clause S → Prop) :=
  fun c => T c ∨ ∃ i, f i c

/-- Only finitely many added axiom sets enter a Horn proof. -/
theorem support (f : I → Clause S → Prop) {A : Alg S} {R : A → A → Prop} {x y}
    (h : Proof (unionWith T f) A R x y) :
    ∃ L : List I, ∀ U : Clause S → Prop, (∀ c, T c → U c) →
      (∀ i ∈ L, ∀ c, f i c → U c) → Proof U A R x y := by
  induction h with
  | given g => exact ⟨[],fun _ _ _ => .given g⟩
  | refl => exact ⟨[],fun _ _ _ => .refl _⟩
  | symm _ ih =>
    obtain ⟨L,k⟩ := ih
    exact ⟨L,fun U a b => .symm (k U a b)⟩
  | trans _ _ i j =>
    obtain ⟨L,k⟩ := i
    obtain ⟨M,l⟩ := j
    exact ⟨L ++ M,fun U a b => .trans (k U a fun _ t => b _ (List.mem_append_left _ t))
      (l U a fun _ t => b _ (List.mem_append_right _ t))⟩
  | op op _ ih =>
    obtain ⟨L,k⟩ := Classical.skolem.mp ih
    exact ⟨(List.ofFn L).flatMap id,fun U a b => .op op fun i =>
      k i U a fun _ t => b _ (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,t⟩)⟩
  | rule c k r _ ih =>
    obtain ⟨L,l⟩ := Classical.skolem.mp (fun i : {e // e ∈ c.premises} => ih i.val i.property)
    have z : ∃ M : List I, ∀ U : Clause S → Prop, (∀ c, T c → U c) →
        (∀ i ∈ M, ∀ c, f i c → U c) → U c := by
      rcases k with t|⟨i,t⟩
      · exact ⟨[],fun _ a _ => a _ t⟩
      · exact ⟨[i],fun _ _ b => b i (by simp) _ t⟩
    obtain ⟨M,m⟩ := z
    refine ⟨M ++ c.premises.attach.flatMap L,fun U a b =>
      .rule c (m U a fun _ t => b _ (List.mem_append_left _ t)) r fun e he => ?_⟩
    exact l ⟨e,he⟩ U a fun _ t => b _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⟨e,he⟩,List.mem_attach _ _,t⟩))

theorem compactness {c} (h : consequence T c) :
    ∃ L : List (Subtype T), consequence (fun d => ∃ i ∈ L, i.val = d) c := by
  let f := fun i : Subtype T => fun d => i.val = d
  have e : unionWith (fun _ => False) f = T := by
    funext d
    apply propext
    exact ⟨fun k => k.elim False.elim (fun ⟨i,g⟩ => g ▸ i.property),
      fun t => .inr ⟨⟨d,t⟩,rfl⟩⟩
  rw [← e] at h
  obtain ⟨L,k⟩ := support f ((completeness c).mpr h)
  exact ⟨L,(completeness c).mp (k _ (fun _ => False.elim) fun i t _ g => ⟨i,t,g⟩)⟩

namespace Extension
def add (T U : Clause S → Prop) : Extension T where
  laws := consequence (fun c => T c ∨ U c)
  above _ t := incl _ (.inl t)
  closed := by
    intro c h
    change Laws (ModelsOf (consequence (fun c => T c ∨ U c))) c at h
    rw [closed_models] at h
    exact h

theorem add_le {U : Clause S → Prop} {E : Extension T} :
    add T U ≤ E ↔ ∀ c, U c → E.laws c := by
  refine ⟨fun h c k => h c (incl _ (.inr k)),?_⟩
  intro h c g
  apply E.closed
  intro A a
  exact g A fun d k => a d (k.elim (E.above d) (h d))

theorem sup_eq (f : I → Extension T) :
    iSup f = add T (fun c => ∃ i, (f i).laws c) := by
  apply antisymm
  · exact iSup_le fun i c h => add_le.mp (refl _) c ⟨i,h⟩
  · exact add_le.mpr fun c ⟨i,t⟩ => le_iSup f i c t

theorem single_compact (c : Clause S) : Compact.{u,v} (add T (fun d => c = d)) := by
  intro I f h
  have g := add_le.mp h c rfl
  rw [sup_eq] at g
  change consequence (unionWith T (fun i => (f i).laws)) c at g
  obtain ⟨L,k⟩ := support (fun i => (f i).laws) ((completeness c).mpr g)
  refine ⟨L,fun E a => add_le.mpr ?_⟩
  rintro _ rfl
  exact E.closed _ ((completeness _).mp (k E.laws E.above a))

theorem algebraic : Algebraic.{u,u} (Extension T) := by
  intro E
  let f := fun i : Subtype E.laws => add T (fun d => i.val = d)
  refine ⟨_,f,fun _ => single_compact _,antisymm (iSup_le ?_) ?_⟩
  · intro i
    exact add_le.mpr fun _ e => e ▸ i.property
  · intro c t
    exact add_le.mp (le_iSup f ⟨c,t⟩) c rfl
end Extension

theorem dually_algebraic : DuallyAlgebraic.{u+1,u} (SubQ T) :=
  (dual T).dual_algebraic Extension.algebraic
end UniversalAlgebra.Quasi
