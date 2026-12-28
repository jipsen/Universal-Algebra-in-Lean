import UniversalAlgebra.Horn.Basic

namespace UniversalAlgebra.Horn
open CompleteOrder
universe s r u v
variable {L : Signature.{s,r}} {A : Obj.{s,r,u} L} {B : Obj.{s,r,v} L} {T : Theory L}

def Fires (T : Theory L) (A : Obj L) (P : Fact L A → Prop) :=
  ∀ c, T c → ∀ ρ : Fin c.n → A, (∀ a ∈ c.premises, P (a.map (A.eval ρ))) →
    P (c.goal.map (A.eval ρ))

/-- Predicate on ground atoms, including all true atoms. Equality and
substitution into relations are part of its closure conditions. -/
structure Con (T : Theory L) (A : Obj L) where
  has : Fact L A → Prop
  base : ∀ a, A.trueAt a → has a
  sym : ∀ {x y}, has (.eq x y) → has (.eq y x)
  tr : ∀ {x y z}, has (.eq x y) → has (.eq y z) → has (.eq x z)
  op : ∀ {n} (f : L.Func n) (x y : Fin n → A), (∀ i, has (.eq (x i) (y i))) →
    has (.eq (A.act f x) (A.act f y))
  subst : ∀ {n} (p : L.Rel n) (x y : Fin n → A), (∀ i, has (.eq (x i) (y i))) →
    has (.rel p x) → has (.rel p y)
  rule : Fires T A has

namespace Con
instance : LE (Con T A) := ⟨fun c d => ∀ a, c.has a → d.has a⟩
theorem ext {c d : Con T A} (e : ∀ a, c.has a ↔ d.has a) : c = d := by
  have z := funext fun a => propext (e a)
  cases c; cases d; cases z; rfl

instance : CompleteOrder (Con T A) where
  refl _ _ h := h
  trans h g a e := g a (h a e)
  antisymm h g := ext fun a => ⟨h a,g a⟩
  infimum P := {
    has := fun a => ∀ d, P d → d.has a
    base := fun a h d _ => d.base a h
    sym := fun h d k => d.sym (h d k)
    tr := fun h g d k => d.tr (h d k) (g d k)
    op := fun f x y h d k => d.op f x y fun i => h i d k
    subst := fun p x y h g d k => d.subst p x y (fun i => h i d k) (g d k)
    rule := fun c t ρ h d k => d.rule c t ρ fun a g => h a g d k }
  lower h _ g := g _ h
  greatest h a g d k := h d k a g

def eqPart (c : Con T A) : Congruence A.alg.model where
  r x y := c.has (.eq x y)
  iseqv := ⟨fun x => c.base _ (show x = x from rfl),c.sym,c.tr⟩
  compatible := c.op

def quotient (c : Con T A) : Obj L :=
  ⟨⟨_,c.eqPart.quotientModel⟩,fun {_} p t =>
    ∃ x, c.eqPart.mkQ.toFun ∘ x = t ∧ c.has (.rel p x)⟩

def q (c : Con T A) : Hom A c.quotient :=
  ⟨c.eqPart.mkQ,fun {_} p t h => ⟨t,rfl,c.base (.rel p t) h⟩⟩

theorem onto (c : Con T A) : c.q.Onto := c.eqPart.mkQ_surjective

theorem exact_q (c : Con T A) (a : Fact L A) :
    c.quotient.trueAt (a.map c.q.toFun) ↔ c.has a := by
  cases a with
  | eq => exact c.eqPart.mkQ_eq_mkQ
  | rel p t =>
    refine ⟨?_,fun h => ⟨t,rfl,h⟩⟩
    rintro ⟨x,e,h⟩
    exact c.subst p x t (fun i => c.eqPart.mkQ_eq_mkQ.mp (congrFun e i)) h

theorem model (c : Con T A) : Models T c.quotient := by
  intro d k ρ h
  obtain ⟨σ,rfl⟩ := liftTuple c.q.toFun c.onto ρ
  have eq (a : Atom L d.n) : Sat c.quotient (c.q.toFun ∘ σ) a ↔
      c.has (a.map (A.eval σ)) := by
    unfold Sat
    rw [← c.q.natural,c.exact_q]
  exact (eq _).mpr (c.rule d k σ fun a t => (eq a).mp (h a t))

def kernel (f : Hom A B) (b : Models T B) : Con T A where
  has a := B.trueAt (a.map f.toFun)
  base _ := f.push
  sym h := Eq.symm h
  tr h g := Eq.trans h g
  op g x y h := by
    change f (A.act g x) = f (A.act g y)
    exact (f.map_op g x).trans ((congrArg (B.act g) (funext h)).trans (f.map_op g y).symm)
  subst p x y h g := by
    change B.rel p (f.toFun ∘ y)
    rw [show f.toFun ∘ y = f.toFun ∘ x from (funext h).symm]
    exact g
  rule := by
    intro c t ρ h
    rw [f.natural]
    apply b c t
    intro a k
    unfold Sat
    rw [← f.natural]
    exact h a k

theorem bottom (m : Models T A) (a : Fact L A) : (⊥ : Con T A).has a ↔ A.trueAt a := by
  refine ⟨fun h => ?_,(⊥ : Con T A).base _⟩
  have k := bot_le (kernel (Hom.identity A) m) a h
  change A.trueAt (a.map id) at k
  simpa using k

/-- Factor through a quotient when every added fact is true in the target. -/
def lift (c : Con T A) (f : Hom A B) (h : ∀ a, c.has a → B.trueAt (a.map f.toFun)) :
    Hom c.quotient B where
  toHom := c.eqPart.lift f.toHom (fun ⦃x y⦄ => h (.eq x y))
  preserve := by
    rintro n p _ ⟨x,rfl,k⟩
    exact h (.rel p x) k

def first (f : Hom A B) (b : Models T B) : Hom (kernel f b).quotient B :=
  (kernel f b).lift f (fun _ h => h)

theorem first_embeds (f : Hom A B) (b : Models T B) : (first f b).Embeds := by
  let c := kernel f b
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := c.onto x
    obtain ⟨d,rfl⟩ := c.onto y
    exact c.eqPart.mkQ_eq_mkQ.mpr
  intro n p t
  obtain ⟨x,rfl⟩ := liftTuple c.q.toFun c.onto t
  exact (c.exact_q (.rel p x)).mpr

theorem first_onto (f : Hom A B) (b : Models T B) (hf : f.Onto) : (first f b).Onto := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨(kernel f b).q x,rfl⟩
end Con
end UniversalAlgebra.Horn
