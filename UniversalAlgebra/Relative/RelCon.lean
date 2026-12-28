import UniversalAlgebra.Quasivariety.Basic

namespace UniversalAlgebra.Quasi
open Birkhoff CompleteOrder
universe u v
variable {S : Nat → Type u} {T : Clause S → Prop} {A B : Alg S}

abbrev valAt (A : Alg S) {n} (ρ : Fin n → A) := @eval S n A A.model.ops ρ

def Fires (T : Clause S → Prop) (A : Alg S) (r : A → A → Prop) :=
  ∀ c, T c → ∀ ρ : Fin c.n → A,
    (∀ e ∈ c.premises, r (valAt A ρ e.1) (valAt A ρ e.2)) →
    r (valAt A ρ c.goal.1) (valAt A ρ c.goal.2)

abbrev factor (A : Alg S) (d : Congruence A.model) : Alg S := ⟨_,d.quotientModel⟩

theorem kernel_rule (f : Algebra.Hom A B) (h : ModelsOf T B) : Fires T A f.ker.r := by
  intro c k ρ g
  change f _ = f _
  unfold valAt
  rw [f.map_term,f.map_term]
  apply h c k
  intro e he
  unfold Sat
  rw [← f.map_term,← f.map_term]
  exact g e he

theorem quotient_iff (d : Congruence A.model) :
    ModelsOf T (factor A d) ↔ Fires T A d.r := by
  constructor
  · intro h
    have k := kernel_rule (A := A) (B := factor A d) d.mkQ h
    rw [d.ker_mkQ] at k
    exact k
  intro h c k ρ g
  obtain ⟨σ,rfl⟩ := liftTuple d.mkQ d.mkQ_surjective ρ
  have eq (e : Eqn S c.n) : Sat (factor A d) (d.mkQ.toFun ∘ σ) e ↔
      d.r (valAt A σ e.1) (valAt A σ e.2) := by
    unfold Sat valAt
    rw [← d.mkQ.map_term,← d.mkQ.map_term,d.mkQ_eq_mkQ]
  exact (eq _).mpr (h c k σ fun e he => (eq e).mp (g e he))

structure Rel (T : Clause S → Prop) (A : Alg S) where
  con : Congruence A.model
  rule : Fires T A con.r

namespace Rel
instance : LE (Rel T A) := ⟨fun a b => a.con ≤ b.con⟩
instance : CompleteOrder (Rel T A) where
  refl a := refl a.con
  trans h k := fun _ _ e => k (h e)
  antisymm := by
    rintro ⟨a,_⟩ ⟨b,_⟩ h k
    cases (antisymm (a := a) (b := b) h k)
    rfl
  infimum P := ⟨iInf (fun i : Subtype P => i.val.con),by
    intro c k ρ g
    apply (Congruence.inf_iff _).mpr
    intro i
    exact i.val.rule c k ρ fun e he => (Congruence.inf_iff _).mp (g e he) i⟩
  lower {P a} h := iInf_le (fun i : Subtype P => i.val.con) ⟨a,h⟩
  greatest {P a} h := le_iInf (a := a.con) (f := fun i : Subtype P => i.val.con) fun i => h _ i.property

def kernel (f : Algebra.Hom A B) (h : ModelsOf T B) : Rel T A := ⟨f.ker,kernel_rule f h⟩
theorem model (a : Rel T A) : ModelsOf T (factor A a.con) := (quotient_iff _).mpr a.rule

theorem zero (h : ModelsOf T A) {x y : A} :
    (⊥ : Rel T A).con.r x y ↔ x = y :=
  ⟨fun e => bot_le (kernel (Hom.id A.model) h) e,fun e => e ▸ (⊥ : Rel T A).con.iseqv.refl _⟩
end Rel

/-- Horn deduction over an algebra with additional ground assumptions R. -/
inductive Proof (T : Clause S → Prop) (A : Alg S) (R : A → A → Prop) : A → A → Prop
  | given {x y} : R x y → Proof T A R x y
  | refl (x) : Proof T A R x x
  | symm {x y} : Proof T A R x y → Proof T A R y x
  | trans {x y z} : Proof T A R x y → Proof T A R y z → Proof T A R x z
  | op {n} (f : S n) {x y : Fin n → A} : (∀ j, Proof T A R (x j) (y j)) →
      Proof T A R (@Ops.act S A A.model.ops n f x) (@Ops.act S A A.model.ops n f y)
  | rule (c) : T c → ∀ ρ : Fin c.n → A,
      (∀ e ∈ c.premises, Proof T A R (valAt A ρ e.1) (valAt A ρ e.2)) →
      Proof T A R (valAt A ρ c.goal.1) (valAt A ρ c.goal.2)

namespace Rel
def gen (T : Clause S → Prop) (A : Alg S) (R : A → A → Prop) : Rel T A :=
  ⟨⟨⟨Proof T A R,⟨Proof.refl,Proof.symm,Proof.trans⟩⟩,fun f _ _ => Proof.op f⟩,Proof.rule⟩

theorem gen_le {R : A → A → Prop} {a : Rel T A} :
    gen T A R ≤ a ↔ ∀ x y, R x y → a.con.r x y := by
  refine ⟨fun h _ _ e => h (Proof.given e),?_⟩
  intro h x y e
  change Proof T A R x y at e
  induction e with
  | given k => exact h _ _ k
  | refl => exact a.con.iseqv.refl _
  | symm _ ih => exact a.con.iseqv.symm ih
  | trans _ _ i j => exact a.con.iseqv.trans i j
  | op f _ ih => exact a.con.compatible f _ _ ih
  | rule c k r _ ih => exact a.rule c k r ih

def basis (T : Clause S → Prop) (A : Alg S) : PairBasis (Rel T A) A where
  has a p := a.con.r p.1 p.2
  gen L := gen T A (fun x y => (x,y) ∈ L)
  order h x y e := h (x,y) e
  test := by
    intro L c
    exact gen_le.trans ⟨fun h p hp => h _ _ hp,fun h x y e => h (x,y) e⟩

theorem supports : FactBasis.Supports.{u,v} (basis T A) := by
  intro I f p h
  rcases p with ⟨x,y⟩
  let R := fun x y : A => ∃ i, (f i).con.r x y
  have g : iSup f ≤ gen T A R := iSup_le fun i _ _ e => Proof.given ⟨i,e⟩
  have e : Proof T A R x y := g h
  clear h
  change ∃ L : List I, ∀ d : Rel T A, (∀ i ∈ L, f i ≤ d) → d.con.r x y
  induction e with
  | given k =>
    obtain ⟨i,k⟩ := k
    exact ⟨[i],fun _ a => a i (by simp) k⟩
  | refl => exact ⟨[],fun d _ => d.con.iseqv.refl _⟩
  | symm _ ih =>
    obtain ⟨L,k⟩ := ih
    exact ⟨L,fun d a => d.con.iseqv.symm (k d a)⟩
  | trans _ _ i j =>
    obtain ⟨L,k⟩ := i
    obtain ⟨M,l⟩ := j
    exact ⟨L ++ M,fun d a => d.con.iseqv.trans (k d fun _ t => a _ (List.mem_append_left _ t))
      (l d fun _ t => a _ (List.mem_append_right _ t))⟩
  | op op _ ih =>
    obtain ⟨L,k⟩ := Classical.skolem.mp ih
    exact ⟨(List.ofFn L).flatMap id,fun d a => d.con.compatible op _ _ fun i =>
      k i d fun _ t => a _ (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,t⟩)⟩
  | rule c k r _ ih =>
    obtain ⟨L,l⟩ := Classical.skolem.mp (fun i : {e // e ∈ c.premises} => ih i.val i.property)
    exact ⟨c.premises.attach.flatMap L,fun d a => d.rule c k r fun e he =>
      l ⟨e,he⟩ d fun _ t => a _ (List.mem_flatMap.mpr ⟨⟨e,he⟩,List.mem_attach _ _,t⟩)⟩

theorem algebraic : Algebraic.{u,u} (Rel T A) := (basis T A).algebraic supports
theorem compact_iff (a : Rel T A) : Compact.{u,u} a ↔ ∃ L, (basis T A).gen L = a :=
  (basis T A).compact_iff supports a
end Rel
end UniversalAlgebra.Quasi
