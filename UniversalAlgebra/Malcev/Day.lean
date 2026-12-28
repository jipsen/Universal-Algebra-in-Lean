import UniversalAlgebra.Malcev.TermConditions

namespace UniversalAlgebra.Conditions
open CompleteOrder Congruence
universe u
variable {S : Nat → Type u} {T : Theory S} {A : Type u} {a : Model T A}

/-- Iterated symmetric relational products. -/
def spanRel (b d : Congruence a) : Nat → A → A → Prop
  | 0 => b.r
  | n+1 => fun x w => ∃ y z, spanRel b d n x y ∧ d.r y z ∧ spanRel b d n z w

variable (b d : Congruence a)
theorem span_refl (n) (x) : spanRel b d n x x := by
  induction n with
  | zero => exact b.iseqv.refl _
  | succ n ih => exact ⟨x,x,ih,d.iseqv.refl _,ih⟩

theorem span_symm (n) {x y} (h : spanRel b d n x y) : spanRel b d n y x := by
  induction n generalizing x y with
  | zero => exact b.iseqv.symm h
  | succ n ih =>
    obtain ⟨p,q,l,m,r⟩ := h
    exact ⟨q,p,ih r,d.iseqv.symm m,ih l⟩

theorem span_compat (n) (t : TermOn S Four) (ρ σ : Four → A)
    (e : ∀ i, spanRel b d n (ρ i) (σ i)) :
    spanRel b d n (val a ρ t) (val a σ t) := by
  induction n generalizing ρ σ with
  | zero => exact compat a b t ρ σ e
  | succ n ih =>
    simp only [spanRel] at e
    obtain ⟨p,k⟩ := Classical.skolem.mp e
    obtain ⟨q,l⟩ := Classical.skolem.mp k
    exact ⟨_,_,ih ρ p (fun i => (l i).1),compat a d t p q (fun i => (l i).2.1),
      ih q σ (fun i => (l i).2.2)⟩

theorem day_shift (h : Day T) (α : Congruence a) (n : Nat)
    (ih : ∀ x y, α.r x y → spanRel b d n x y → d.r x y)
    {x y z w} (e : α.r x w) (l : spanRel b d n x y) (m : d.r y z)
    (r : spanRel b d n z w) (da : d ≤ α) : d.r x w := by
  let E := fun t : TermOn S Four => val a (quad x y z w) t
  let F := fun t : TermOn S Four => val a (quad x x w w) t
  let G := fun t : TermOn S Four => val a (quad x y y w) t
  let Good := fun t => Law T (fun ρ : Four → _ => ρ .x = ρ .w ∧ ρ .y = ρ .z) (.var .x) t
  have bridge (t) (g : Good t) : d.r (E t) (F t) := by
    apply ih
    · have k := compat a α t (quad x y y x) (quad x y z w) (by
        intro i; cases i
        · exact α.iseqv.refl _
        · exact α.iseqv.refl _
        · exact da m
        · exact e)
      have j := compat a α t (quad x x x x) (quad x x w w) (by
        intro i; cases i
        · exact α.iseqv.refl _
        · exact α.iseqv.refl _
        · exact e
        · exact e)
      rw [← g a _ ⟨rfl,rfl⟩] at k j
      exact α.iseqv.trans (α.iseqv.symm k) j
    · apply span_compat
      intro i; cases i
      · exact span_refl _ _ _ _
      · exact span_symm _ _ _ l
      · exact r
      · exact span_refl _ _ _ _
  have odd (t) : d.r (E t) (G t) := by
    apply compat
    intro i; cases i
    · exact d.iseqv.refl _
    · exact d.iseqv.refl _
    · exact d.iseqv.symm m
    · exact d.iseqv.refl _
  suffices ∀ q, Terms Good
      (Law T (fun ρ => ρ .x = ρ .y ∧ ρ .z = ρ .w)) (Law T (fun ρ => ρ .y = ρ .z))
      (.var .x) q → d.r x (E q) from this _ h
  intro q k
  induction k with
  | start => exact d.iseqv.refl _
  | @step p s t hp gs _ j k prev =>
    have eq : F p = F s := j a (quad x x w w) ⟨rfl,rfl⟩
    have eq' : G s = G t := k a (quad x y y w) rfl
    have v := bridge p hp.last
    have u := odd s
    rw [eq] at v
    rw [eq'] at u
    exact d.iseqv.trans prev (d.iseqv.trans v (d.iseqv.trans (d.iseqv.symm (bridge s gs))
      (d.iseqv.trans u (d.iseqv.symm (odd t)))))

theorem cm_of_day (h : Day T) : CM T := by
  intro A a α β γ le x w e
  let δ := (α ⊓ β) ⊔ γ
  have da : δ ≤ α := join_le.mpr ⟨fun _ _ g => (split g).1,le⟩
  have bound (n) : ∀ u v, α.r u v → spanRel β δ n u v → δ.r u v := by
    induction n with
    | zero => exact fun _ _ l r => leftJoin _ _ (pair l r)
    | succ n ih =>
      rintro u v k ⟨y,z,l,m,r⟩
      exact day_shift β δ h α n ih k l m r da
  obtain ⟨k,path⟩ := split e
  have reach : ∃ n, spanRel β δ n x w := by
    apply along path (fun y => ∃ n, spanRel β δ n x y) ⟨0,β.iseqv.refl _⟩
    rintro y z ⟨n,p⟩ (g|g)
    · have grow : ∀ i, spanRel β δ i y z := by
        intro i
        induction i with
        | zero => exact g
        | succ i ih => exact ⟨z,z,ih,δ.iseqv.refl _,span_refl _ _ _ _⟩
      exact ⟨n+1,y,y,p,δ.iseqv.refl _,grow n⟩
    · exact ⟨n+1,y,z,p,rightJoin _ _ g,span_refl _ _ _ _⟩
  obtain ⟨n,p⟩ := reach
  exact bound n x w k p

theorem day_iff : CM T ↔ Day T := ⟨day_of_cm,cm_of_day⟩
end UniversalAlgebra.Conditions

namespace UniversalAlgebra.Conditions
open CompleteOrder Congruence
universe u
variable {S : Nat → Type u} {T : Theory S}

theorem cm_of_cd (h : CD T) : CM T := by
  intro A a α β γ _
  exact CompleteOrder.trans (h a α β γ) (join_le.mpr
    ⟨leftJoin _ _, fun _ _ e => rightJoin _ _ (split e).2⟩)

def Majority (T : Theory S) (p : TermOn S Three) :=
  ∀ {A : Type u} (a : Model T A) x y,
    val a (tri x x y) p = x ∧ val a (tri x y x) p = x ∧ val a (tri y x x) p = x

theorem majority_cd {p : TermOn S Three} (h : Majority T p) : CD T := by
  apply cd_of_jonsson
  refine .step (s := p) (.start (fun {_} _ _ _ => rfl)) ?_ ?_ ?_ ?_
  · intro A a ρ e
    have k : ρ = tri (ρ .x) (ρ .y) (ρ .x) := by
      funext i; cases i
      · rfl
      · rfl
      · exact e.symm
    exact (congrArg (fun σ => val a σ p) k |>.trans (h a _ _).2.1).symm
  · exact fun {_} _ _ e => e
  · intro A a ρ e
    have k : ρ = tri (ρ .x) (ρ .x) (ρ .z) := by
      funext i; cases i
      · rfl
      · exact e.symm
      · rfl
    exact (congrArg (fun σ => val a σ p) k |>.trans (h a _ _).1).symm
  · intro A a ρ e
    have k : ρ = tri (ρ .x) (ρ .z) (ρ .z) := by
      funext i; cases i
      · rfl
      · exact e
      · rfl
    exact (congrArg (fun σ => val a σ p) k).trans (h a _ _).2.2
end UniversalAlgebra.Conditions
