import Equational.InvariantQuotient
import Equational.Algebraicity

namespace Equational
open CompleteOrder
universe s u v
variable {S : Nat → Type s} {T : Theory S} {A : Type u} {a : Model T A} {I : Type v}

namespace Congruence
instance : LE (Congruence a) := ⟨fun c d => ∀ ⦃x y⦄, c.r x y → d.r x y⟩
instance : CompleteOrder (Congruence a) where
  refl _ _ _ e := e
  trans h k _ _ x := k (h x)
  antisymm h k := ext fun _ _ => ⟨fun e => h e,fun e => k e⟩
  infimum := intersection a
  lower h _ _ k := k _ h
  greatest h _ _ e c ht := h c ht e

theorem bot_iff {x y : A} : (⊥ : Congruence a).r x y ↔ x = y :=
  ⟨fun h => bot_le (diag a) h,fun e => e ▸ (bot : Congruence a).iseqv.refl x⟩

theorem inf_iff (f : I → Congruence a) {x y : A} :
    (iInf f).r x y ↔ ∀ i, (f i).r x y := by
  constructor
  · exact fun e i => iInf_le f i e
  · rintro h _ ⟨i,rfl⟩
    exact h i

def preimage {B : Type v} {b : Model T B} (g : Hom a b) (c : Congruence b) :
    Congruence a where
  r x y := c.r (g x) (g y)
  iseqv := ⟨fun _ => c.iseqv.refl _,c.iseqv.symm,c.iseqv.trans⟩
  compatible op x y h := by
    rw [g.map_op,g.map_op]
    exact c.compatible op _ _ h

/-- A finite list of indices suffices for each related pair in a join. -/
def supported (f : I → Congruence a) : Congruence a where
  r x y := ∃ L : List I, ∀ c : Congruence a, (∀ i ∈ L, f i ≤ c) → c.r x y
  iseqv := by
    constructor
    · exact fun x => ⟨[],fun c _ => c.iseqv.refl x⟩
    · rintro x y ⟨L,h⟩
      exact ⟨L,fun c k => c.iseqv.symm (h c k)⟩
    · rintro x y z ⟨L,h⟩ ⟨M,k⟩
      exact ⟨L ++ M,fun c g => c.iseqv.trans
        (h c fun i hi => g i (List.mem_append.mpr (.inl hi)))
        (k c fun i hi => g i (List.mem_append.mpr (.inr hi)))⟩
  compatible op x y h := by
    obtain ⟨L,k⟩ := Classical.skolem.mp h
    refine ⟨(List.ofFn L).flatMap id,fun c g => c.compatible op x y ?_⟩
    intro j
    exact k j c fun i hi => g i (List.mem_flatMap.mpr
      ⟨L j,List.mem_ofFn.mpr ⟨j,rfl⟩,hi⟩)

theorem finite_support (f : I → Congruence a) {x y} (h : (iSup f).r x y) :
    ∃ L : List I, ∀ c : Congruence a, (∀ i ∈ L, f i ≤ c) → c.r x y := by
  have k : iSup f ≤ supported f :=
    iSup_le fun i _ _ e => ⟨[i],fun _ g => g i (by simp) e⟩
  exact k h

def principal (a : Model T A) (x y : A) := generated a (fun u v => u = x ∧ v = y)
theorem principal_le {x y} {c : Congruence a} : principal a x y ≤ c ↔ c.r x y := by
  constructor
  · exact fun h => h (subset_generated a _ ⟨rfl,rfl⟩)
  · intro e
    apply (generated_le_iff _ _).mpr
    rintro _ _ ⟨rfl,rfl⟩
    exact e
end Congruence

namespace InvCon
theorem forget_inf (f : I → InvCon a) :
    (iInf f).toCongruence = iInf (fun i => (f i).toCongruence) := by
  apply Congruence.ext
  intro x y
  rw [Congruence.inf_iff]
  constructor
  · exact fun h i => iInf_le f i h
  · rintro h _ ⟨i,rfl⟩
    exact h i

/-- Pulling the ordinary join back under an endomorphism gives an upper
bound for every factor. This proof includes the empty join. -/
theorem forget_sup (f : I → InvCon a) :
    (iSup f).toCongruence = iSup (fun i => (f i).toCongruence) := by
  let g := fun i => (f i).toCongruence
  let d : InvCon a := {
    toCongruence := iSup g
    stable := by
      intro h x y e
      have k : iSup g ≤ Congruence.preimage h (iSup g) :=
        iSup_le fun i _ _ t => le_iSup g i ((f i).stable h t)
      exact k e }
  apply antisymm
  · have k : iSup f ≤ d := iSup_le fun i => le_iSup g i
    exact k
  · exact iSup_le fun i => le_iSup f i

theorem finite_support (f : I → InvCon a) {x y} (h : (iSup f).r x y) :
    ∃ L : List I, ∀ c : InvCon a, (∀ i ∈ L, f i ≤ c) → c.r x y := by
  change (iSup f).toCongruence.r x y at h
  rw [forget_sup] at h
  obtain ⟨L,k⟩ := Congruence.finite_support _ h
  exact ⟨L,fun c e => k c.toCongruence e⟩

def generated (a : Model T A) (R : A → A → Prop) :=
  intersection (a := a) (fun c => ∀ ⦃x y⦄, R x y → c.r x y)

theorem generated_le {R : A → A → Prop} {c : InvCon a} :
    generated a R ≤ c ↔ ∀ ⦃x y⦄, R x y → c.r x y :=
  ⟨fun h _ _ e => h (fun _ k => k e),fun h _ _ e => e c h⟩

def principal (a : Model T A) (x y : A) := generated a (fun u v => u = x ∧ v = y)
theorem principal_le {x y} {c : InvCon a} : principal a x y ≤ c ↔ c.r x y := by
  rw [principal,generated_le]
  constructor
  · exact fun h => h ⟨rfl,rfl⟩
  · rintro h _ _ ⟨rfl,rfl⟩
    exact h

/-- Generate an ordinary congruence from the endomorphism orbit of R. -/
theorem orbit (a : Model T A) (R : A → A → Prop) :
    (generated a R).toCongruence = Congruence.generated a
      (fun x y => ∃ (f : Hom a a) (u v : A), R u v ∧ f u = x ∧ f v = y) := by
  let P := fun x y => ∃ (f : Hom a a) (u v : A), R u v ∧ f u = x ∧ f v = y
  let c := Congruence.generated a P
  let d : InvCon a := {
    toCongruence := c
    stable := by
      intro g x y e
      have k : c ≤ Congruence.preimage g c := by
        apply (Congruence.generated_le_iff _ _).mpr
        rintro _ _ ⟨f,u,v,h,rfl,rfl⟩
        exact Congruence.subset_generated a P ⟨g.comp f,u,v,h,rfl,rfl⟩
      exact k e }
  apply antisymm
  · have h : generated a R ≤ d := generated_le.mpr fun x y e =>
      Congruence.subset_generated a P ⟨Hom.id a,x,y,e,rfl,rfl⟩
    exact h
  · apply (Congruence.generated_le_iff _ _).mpr
    rintro _ _ ⟨f,u,v,h,rfl,rfl⟩
    exact (generated a R).stable f (fun _ k => k h)
end InvCon
end Equational
