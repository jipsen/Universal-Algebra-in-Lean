import UniversalAlgebra.Horn.Quotient

namespace UniversalAlgebra.Horn
open CompleteOrder
universe s r u v
variable {L : Signature.{s,r}} {T : Theory L} {A : Obj.{s,r,u} L}
  {P : Fact L A → Prop}

inductive Proof (T : Theory L) (A : Obj L) (P : Fact L A → Prop) : Fact L A → Prop
  | given {a} : P a → Proof T A P a
  | true_ {a} : A.trueAt a → Proof T A P a
  | sym {x y} : Proof T A P (.eq x y) → Proof T A P (.eq y x)
  | tr {x y z} : Proof T A P (.eq x y) → Proof T A P (.eq y z) → Proof T A P (.eq x z)
  | op {n} (f : L.Func n) (x y : Fin n → A) : (∀ i, Proof T A P (.eq (x i) (y i))) →
      Proof T A P (.eq (A.act f x) (A.act f y))
  | subst {n} (p : L.Rel n) (x y : Fin n → A) : (∀ i, Proof T A P (.eq (x i) (y i))) →
      Proof T A P (.rel p x) → Proof T A P (.rel p y)
  | rule (c) : T c → ∀ ρ : Fin c.n → A, (∀ a ∈ c.premises, Proof T A P (a.map (A.eval ρ))) →
      Proof T A P (c.goal.map (A.eval ρ))

def gen (T : Theory L) (A : Obj L) (P : Fact L A → Prop) : Con T A :=
  ⟨Proof T A P,fun _ => Proof.true_,Proof.sym,Proof.tr,Proof.op,Proof.subst,Proof.rule⟩

theorem gen_le {d : Con T A} : gen T A P ≤ d ↔ ∀ a, P a → d.has a := by
  refine ⟨fun h _ g => h _ (.given g),?_⟩
  intro h a e
  change Proof T A P a at e
  induction e with
  | given k => exact h _ k
  | true_ k => exact d.base _ k
  | sym _ k => exact d.sym k
  | tr _ _ i j => exact d.tr i j
  | op f x y _ k => exact d.op f x y k
  | subst p x y _ _ i j => exact d.subst p x y i j
  | rule c t ρ _ k => exact d.rule c t ρ k

abbrev terms (L : Signature) (n : Nat) : Obj L :=
  ⟨⟨TermOn L.Func (Fin n),Free.raw TermOn.ops⟩,fun {_} _ _ => False⟩

abbrev instanceOf {n} (a : Atom L n) : Fact L (terms L n) :=
  a.map (terms L n |>.eval TermOn.var)

def hypotheses {n} (l : List (Atom L n)) (b : Fact L (terms L n)) :=
  ∃ a ∈ l, instanceOf a = b

def Derivable (T : Theory L) (c : Clause L) :=
  Proof T (terms L c.n) (hypotheses c.premises) (instanceOf c.goal)

def interpret {n} (ρ : Fin n → A) : Hom (terms L n) A :=
  ⟨⟨@TermOn.eval L.Func _ A A.ops ρ,fun {_} _ _ => rfl⟩,fun {_} _ _ => False.elim⟩

theorem sound {c : Clause L} (h : Derivable T c) (m : Models T A) : Holds A c := by
  intro ρ k
  let f := interpret (A := A) ρ
  have e (a : Atom L c.n) : (Con.kernel f m).has (instanceOf a) ↔ Sat A ρ a := by
    unfold instanceOf
    change A.trueAt ((a.map _).map f.toFun) ↔ _
    rw [f.natural]
    rfl
  have g : gen T (terms L c.n) (hypotheses c.premises) ≤ Con.kernel f m := by
    apply gen_le.mpr
    rintro _ ⟨a,t,rfl⟩
    exact (e a).mpr (k a t)
  exact (e _).mp (g _ h)

/-- Full completeness in the universe containing the term algebra. -/
theorem completeness (c : Clause L) :
    Derivable T c ↔ ∀ A : Obj.{s,r,s} L, Models T A → Holds A c := by
  refine ⟨fun h _ => sound h,?_⟩
  intro h
  let d := gen T (terms L c.n) (hypotheses c.premises)
  have e (a : Atom L c.n) :
      Sat d.quotient (d.q.toFun ∘ TermOn.var) a ↔ d.has (instanceOf a) := by
    unfold Sat instanceOf
    rw [← d.q.natural,d.exact_q]
  exact (e _).mp (h _ d.model _ fun a t => (e a).mpr (.given ⟨a,t,rfl⟩))

/-- Denials express universal clauses with false conclusion. -/
structure Denial (L : Signature) where
  n : Nat
  premises : List (Atom L n)

def Avoid (A : Obj L) (d : Denial L) :=
  ∀ ρ : Fin d.n → A, (∀ a ∈ d.premises, Sat A ρ a) → False

structure Universal (L : Signature) where
  positive : Theory L
  forbidden : Denial L → Prop
def Universal.Models (U : Universal L) (A : Obj L) :=
  Horn.Models U.positive A ∧ ∀ d, U.forbidden d → Avoid A d

theorem avoid_sub {B : Obj.{s,r,v} L} (f : Hom A B) {d} (h : Avoid B d) : Avoid A d :=
  fun _ k => h _ fun a t => f.sat (k a t)

def Inconsistent (U : Universal L) {n} (l : List (Atom L n)) :=
  ∃ d, U.forbidden d ∧ ∃ σ : Fin d.n → terms L n,
    ∀ a ∈ d.premises, Proof U.positive (terms L n) (hypotheses l)
      (a.map ((terms L n).eval σ))

theorem contradiction {U : Universal L} {n} {l : List (Atom L n)}
    (h : Inconsistent U l) (m : U.Models A) (ρ : Fin n → A) (k : ∀ a ∈ l, Sat A ρ a) : False := by
  obtain ⟨d,t,σ,z⟩ := h
  let f := interpret (A := A) ρ
  have g : gen U.positive (terms L n) (hypotheses l) ≤ Con.kernel f m.1 := by
    apply gen_le.mpr
    rintro _ ⟨a,s,rfl⟩
    change A.trueAt ((a.map ((terms L n).eval TermOn.var)).map f.toFun)
    rw [f.natural]
    exact k a s
  apply m.2 d t (f.toFun ∘ σ)
  intro a s
  unfold Sat
  rw [← f.natural]
  exact g _ (z a s)

theorem consistent_model (U : Universal L) {n} (l : List (Atom L n)) (h : ¬ Inconsistent U l) :
    U.Models (gen U.positive (terms L n) (hypotheses l)).quotient := by
  let b := gen U.positive (terms L n) (hypotheses l)
  refine ⟨b.model,?_⟩
  intro d t ρ k
  obtain ⟨σ,rfl⟩ := liftTuple b.q.toFun b.onto ρ
  apply h
  refine ⟨d,t,σ,fun a s => ?_⟩
  apply (b.exact_q _).mp
  rw [b.q.natural]
  exact k a s

theorem universal_complete (U : Universal L) (c : Clause L) :
    (Derivable U.positive c ∨ Inconsistent U c.premises) ↔
    ∀ A : Obj.{s,r,s} L, U.Models A → Holds A c := by
  constructor
  · rintro (h|h) B b
    · exact sound h b.1
    · exact fun ρ k => False.elim (contradiction h b ρ k)
  intro h
  by_cases z : Inconsistent U c.premises
  · exact .inr z
  left
  let d := gen U.positive (terms L c.n) (hypotheses c.premises)
  have e (a : Atom L c.n) :
      Sat d.quotient (d.q.toFun ∘ TermOn.var) a ↔ d.has (instanceOf a) := by
    unfold Sat instanceOf
    rw [← d.q.natural,d.exact_q]
  exact (e _).mp (h _ (consistent_model U _ z) _ fun a t => (e a).mpr (.given ⟨a,t,rfl⟩))

theorem denial_complete (U : Universal L) (d : Denial L) :
    Inconsistent U d.premises ↔ ∀ A : Obj.{s,r,s} L, U.Models A → Avoid A d := by
  refine ⟨fun h _ m => contradiction h m,?_⟩
  intro h
  apply Classical.byContradiction
  intro z
  let b := gen U.positive (terms L d.n) (hypotheses d.premises)
  apply h _ (consistent_model U _ z) (b.q.toFun ∘ TermOn.var)
  intro a s
  unfold Sat
  rw [← b.q.natural,b.exact_q]
  exact Proof.given ⟨a,s,rfl⟩
end UniversalAlgebra.Horn
