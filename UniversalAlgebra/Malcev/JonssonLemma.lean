import UniversalAlgebra.ModelTheory.Ultraproduct
import UniversalAlgebra.Malcev.TermConditions
import UniversalAlgebra.Morphism.Isomorphism

namespace UniversalAlgebra
open CompleteOrder Congruence
universe u
variable {S : Nat → Type u} {T : Theory S} {A B : Type u} {a : Model T A} {b : Model T B}

theorem SI.of_iso (e : Iso a b) (h : SI b) : SI a := by
  obtain ⟨x,y,ne,k⟩ := (si_iff_pair _).mp h
  refine (si_iff_pair _).mpr ⟨e.inv x,e.inv y,?_,?_⟩
  · intro g
    have c := congrArg e.hom.toFun g
    rw [e.hom_inv_apply,e.hom_inv_apply] at c
    exact ne c
  · intro d hd
    apply k (preimage e.inv d)
    intro l
    apply hd
    intro s t g
    have j : (preimage e.inv d).r (e.hom s) (e.hom t) := by
      change d.r (e.inv (e.hom s)) (e.inv (e.hom t))
      rwa [e.inv_hom_apply,e.inv_hom_apply]
    have m := congrArg e.inv.toFun (bot_iff.mp (l j))
    rw [e.inv_hom_apply,e.inv_hom_apply] at m
    exact bot_iff.mpr m

theorem Hom.ker_cmi (f : Hom a b) (onto : ∀ y, ∃ x, f x = y) (h : SI b) :
    f.ker.CMI := f.ker.quotient_si_iff.mp (SI.of_iso (f.firstIso onto) h)

/-- A completely meet-irreducible congruence is meet-prime under CD. -/
theorem Congruence.CMI.prime {θ : Congruence a} (h : θ.CMI)
    (cd : Distributive a) (r s : Congruence a) (e : r ⊓ s ≤ θ) : r ≤ θ ∨ s ≤ θ := by
  classical
  have k : s ⊓ (θ ⊔ r) ≤ θ :=
    CompleteOrder.trans (cd s θ r) (join_le.mpr
      ⟨fun _ _ g => (split g).2,fun _ _ g => e (pair (split g).2 (split g).1)⟩)
  have j : (θ ⊔ r) ⊓ (θ ⊔ s) ≤ θ :=
    CompleteOrder.trans (cd _ θ s) (join_le.mpr
      ⟨fun _ _ g => (split g).2,fun _ _ g => k (pair (split g).2 (split g).1)⟩)
  obtain ⟨x,y,ne,m⟩ := (cmi_iff θ).mp h
  by_cases l : r ≤ θ
  · exact .inl l
  · right
    apply Classical.byContradiction
    intro bad
    exact ne (j (pair (m _ (leftJoin θ r) (fun g => l (CompleteOrder.trans (rightJoin _ _) g)))
      (m _ (leftJoin θ s) (fun g => bad (CompleteOrder.trans (rightJoin _ _) g)))))

namespace Congruence
variable {R : Theory S} {b' : Model R A}
def retag (b' : Model R A) (eq : a.ops = b'.ops) (c : Congruence a) : Congruence b' where
  r := c.r
  iseqv := c.iseqv
  compatible := by rw [← eq]; exact c.compatible

theorem transfer (eq : a.ops = b'.ops) (cd : Distributive a) : Distributive b' := by
  intro α β γ x y e
  let f := retag a eq.symm
  let d := (f β ⊔ f γ)
  have k : β ⊔ γ ≤ retag b' eq d :=
    join_le.mpr ⟨fun _ _ h => leftJoin (f β) (f γ) h,fun _ _ h => rightJoin (f β) (f γ) h⟩
  let j := (α ⊓ β) ⊔ (α ⊓ γ)
  have l : (f α ⊓ f β) ⊔ (f α ⊓ f γ) ≤ retag a eq.symm j :=
    join_le.mpr ⟨fun _ _ h => leftJoin (α ⊓ β) (α ⊓ γ)
      (pair (split h).1 (split h).2),fun _ _ h => rightJoin (α ⊓ β) (α ⊓ γ)
      (pair (split h).1 (split h).2)⟩
  exact l (cd (f α) (f β) (f γ) (pair (split e).1 (k (split e).2)))
end Congruence

namespace Birkhoff
variable {I : Type u} {D : Alg S} {F : I → Alg S}

/-- Congruence of agreement on a set of coordinates. -/
def coord (j : Algebra.Hom D (Algebra.pi F)) (P : I → Prop) : Congruence D.model where
  r x y := ∀ i, P i → j x i = j y i
  iseqv := ⟨fun _ _ _ => rfl,fun e i k => (e i k).symm,
    fun e h i k => (e i k).trans (h i k)⟩
  compatible op x y h := by
    rw [j.map_op,j.map_op]
    exact fun i k => congrArg (@Ops.act S _ (F i).model.ops _ op)
      (funext fun t => h t i k)

/-- The complements of the sets whose coordinate kernel is not below θ
form a proper filter. The ultrafilter extending it has kernel below θ. -/
theorem coordinate_ultra (j : Algebra.Hom D (Algebra.pi F))
    (inj : ∀ ⦃x y⦄, j x = j y → x = y) (θ : Congruence D.model)
    (properPair : ∃ x y, ¬ θ.r x y)
    (prime : ∀ p q, coord j p ⊓ coord j q ≤ θ → coord j p ≤ θ ∨ coord j q ≤ θ) :
    ∃ U : Ultra I, ∀ ⦃x y⦄, U.mem (fun i => j x i = j y i) → θ.r x y := by
  classical
  let G : IndexFilter I := {
    mem p := ¬ coord j (fun i => ¬ p i) ≤ θ
    full := by
      obtain ⟨x,y,ne⟩ := properPair
      exact fun k => ne (k (x := x) (y := y) fun _ t => False.elim (t trivial))
    up := by
      intro p q hp g k
      exact hp fun _ _ e => k fun i hi => e i (fun t => hi (g i t))
    both := by
      intro p q hp hq k
      have l : coord j (fun i => ¬ p i) ⊓ coord j (fun i => ¬ q i) ≤ θ := by
        intro x y e
        apply k
        intro i hi
        by_cases g : p i
        · exact (split e).2 i (fun t => hi ⟨g,t⟩)
        · exact (split e).1 i g
      exact (prime _ _ l).elim hp hq }
  have proper : ¬ G.mem (fun _ => False) := by
    intro k
    apply k
    intro x y e
    have g := inj (x := x) (y := y) (funext fun i => e i id)
    subst y
    exact θ.iseqv.refl _
  obtain ⟨U,le⟩ := G.extend proper
  refine ⟨U,?_⟩
  intro x y e
  let p := fun i => j x i = j y i
  have l : coord j p ≤ θ := by
    apply Classical.byContradiction
    intro bad
    have k : G.mem (fun i => ¬ p i) := by
      intro g
      exact bad fun _ _ t => g fun i hi => t i (Classical.byContradiction hi)
    exact U.proper (U.up (U.both e (le _ k)) fun _ g => g.2 g.1)
  exact l fun _ t => t

theorem separating_ultra (j : Algebra.Hom D (Algebra.pi F))
    (inj : ∀ ⦃x y⦄, j x = j y → x = y) (cd : Distributive D.model)
    (θ : Congruence D.model) (h : θ.CMI) :
    ∃ U : Ultra I, ∀ ⦃x y⦄, U.mem (fun i => j x i = j y i) → θ.r x y := by
  obtain ⟨x,y,ne,_⟩ := (cmi_iff θ).mp h
  exact coordinate_ultra j inj θ ⟨x,y,ne⟩ (fun _ _ => h.prime cd _ _)

def ClassCD (K : ClassOf S) := ∀ A, K A → Distributive A.model

theorem class_cd_iff (T : Theory S) : ClassCD (Mod T) ↔ Conditions.CD T := by
  -- The operations are unchanged when the laws are forgotten.
  constructor
  · intro h A a
    exact transfer (a := Free.raw a.ops) rfl (h ⟨A,Free.raw a.ops⟩ a.laws)
  · intro h A ha
    exact transfer (a := asModel ha) rfl (h (asModel ha))

/-- Jónsson's lemma. Only the intermediate subalgebra needs distributivity. -/
theorem jonsson_lemma {K : ClassOf S} (cd : ClassCD (𝕍 K)) :
    ∀ A, siPart (𝕍 K) A → ℍ (𝕊 (ℙᵤ K)) A := by
  rintro A ⟨⟨C,⟨E,⟨I,B,k,rfl⟩,j,inj⟩,f,onto⟩,si⟩
  have m : 𝕍 K C := ⟨C,⟨_,⟨I,B,k,rfl⟩,j,inj⟩,Hom.id _,fun x => ⟨x,rfl⟩⟩
  obtain ⟨U,l⟩ := separating_ultra j inj (cd C m) f.ker (f.ker_cmi onto si)
  let g := (U.agreement B).mkQ.comp j
  let q := g.ker.lift f (fun ⦃x y⦄ e => l (x := x) (y := y) ((U.agreement B).mkQ_eq_mkQ.mp e))
  refine ⟨⟨_,g.ker.quotientModel⟩,⟨U.product B,⟨I,B,U,k,rfl⟩,g.factor,g.factor_injective⟩,q,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨g.ker.mkQ x,rfl⟩
end Birkhoff
end UniversalAlgebra
