import Equational.Duality

/-! Fully invariant congruences on arbitrary models. For a fully invariant
kernel, every endomorphism descends. To go back from invariance upstairs to
invariance downstairs we require endomorphisms of the quotient to lift. -/
namespace Equational
open CompleteOrder
universe s u
variable {S : Nat → Type s} {T : Theory S} {A : Type u} {a : Model T A}

structure InvCon (a : Model T A) extends Congruence a where
  stable : ∀ f : Hom a a, ∀ ⦃x y⦄, r x y → r (f x) (f y)

namespace InvCon
instance : LE (InvCon a) := ⟨fun c d => ∀ ⦃x y⦄, c.r x y → d.r x y⟩
theorem ext {c d : InvCon a} (h : ∀ x y, c.r x y ↔ d.r x y) : c = d := by
  cases c with | mk c hc =>
  cases d with | mk d hd =>
  have e : c = d := Congruence.ext h
  subst d
  rfl

def intersection (P : InvCon a → Prop) : InvCon a where
  r x y := ∀ c, P c → c.r x y
  iseqv := ⟨fun x c _ => c.iseqv.refl x,fun h c k => c.iseqv.symm (h c k),
    fun h g c k => c.iseqv.trans (h c k) (g c k)⟩
  compatible f x y h c k := c.compatible f x y (fun i => h i c k)
  stable f _ _ h c k := c.stable f (h c k)

instance : CompleteOrder (InvCon a) where
  refl _ _ _ h := h
  trans h k _ _ x := k (h x)
  antisymm h k := ext fun _ _ => ⟨fun e => h e,fun e => k e⟩
  infimum := intersection
  lower h _ _ k := k _ h
  greatest h _ _ e c ht := h c ht e

variable (θ : InvCon a)

def Lifts : Prop := ∀ g : Hom θ.quotientModel θ.quotientModel,
  ∃ f : Hom a a, ∀ x, θ.mkQ (f x) = g (θ.mkQ x)

def descend (f : Hom a a) : Hom θ.quotientModel θ.quotientModel :=
  θ.lift (θ.mkQ.comp f) (fun ⦃_ _⦄ e => θ.mkQ_eq_mkQ.mpr (θ.stable f e))

def pull (c : InvCon θ.quotientModel) : InvCon a where
  r x y := c.r (θ.mkQ x) (θ.mkQ y)
  iseqv := ⟨fun _ => c.iseqv.refl _,c.iseqv.symm,c.iseqv.trans⟩
  compatible op x y h := by
    rw [θ.mkQ.map_op,θ.mkQ.map_op]
    exact c.compatible op _ _ h
  stable f _ _ h := c.stable (θ.descend f) h

theorem le_pull (c : InvCon θ.quotientModel) : θ ≤ θ.pull c := by
  intro x y h
  change c.r (θ.mkQ x) (θ.mkQ y)
  rw [θ.mkQ_eq_mkQ.mpr h]
  exact c.iseqv.refl _

theorem pull_order {c d : InvCon θ.quotientModel} :
    θ.pull c ≤ θ.pull d ↔ c ≤ d := by
  constructor
  · intro h x y e
    obtain ⟨u,rfl⟩ := θ.mkQ_surjective x
    obtain ⟨v,rfl⟩ := θ.mkQ_surjective y
    exact h (x := u) (y := v) e
  · exact fun h _ _ e => h e

/-- An ordinary congruence above θ induces a well-defined quotient relation. -/
def rel (d : InvCon a) (x y : θ.Quotient) : Prop :=
  ∀ u v, θ.mkQ u = x → θ.mkQ v = y → d.r u v

theorem rel_mk {d : InvCon a} (hd : θ ≤ d) (x y : A) :
    θ.rel d (θ.mkQ x) (θ.mkQ y) ↔ d.r x y := by
  constructor
  · exact fun h => h x y rfl rfl
  · intro e u v hu hv
    exact d.iseqv.trans (hd (θ.mkQ_eq_mkQ.mp hu))
      (d.iseqv.trans e (hd (θ.mkQ_eq_mkQ.mp hv.symm)))

/-- The exact extra condition on an invariant congruence above θ. -/
def QuotientStable (d : InvCon a) : Prop :=
  ∀ g : Hom θ.quotientModel θ.quotientModel, ∀ ⦃x y⦄,
    θ.rel d x y → θ.rel d (g x) (g y)

def pushStable (d : InvCon a) (hd : θ ≤ d) (hs : θ.QuotientStable d) :
    InvCon θ.quotientModel where
  r := θ.rel d
  iseqv := by
    constructor
    · intro x
      obtain ⟨u,rfl⟩ := θ.mkQ_surjective x
      exact (θ.rel_mk hd _ _).mpr (d.iseqv.refl u)
    · exact fun e u v hu hv => d.iseqv.symm (e v u hv hu)
    · intro x y z e k u w hu hw
      obtain ⟨v,hv⟩ := θ.mkQ_surjective y
      exact d.iseqv.trans (e u v hu hv) (k v w hv hw)
  compatible op x y h := by
    obtain ⟨u,rfl⟩ := liftTuple θ.mkQ θ.mkQ_surjective x
    obtain ⟨v,rfl⟩ := liftTuple θ.mkQ θ.mkQ_surjective y
    rw [← θ.mkQ.map_op,← θ.mkQ.map_op]
    exact (θ.rel_mk hd _ _).mpr (d.compatible op u v fun i => h i _ _ rfl rfl)
  stable := hs

/-- Unconditional correspondence. No hypothesis on the endomorphism monoid. -/
theorem image_iff (d : InvCon a) :
    (∃ c, θ.pull c = d) ↔ θ ≤ d ∧ θ.QuotientStable d := by
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨θ.le_pull c,?_⟩
    intro g x y e u v hu hv
    obtain ⟨s,hs⟩ := θ.mkQ_surjective x
    obtain ⟨t,ht⟩ := θ.mkQ_surjective y
    change c.r (θ.mkQ u) (θ.mkQ v)
    rw [hu,hv,← hs,← ht]
    exact c.stable g (e s t hs ht)
  · rintro ⟨h,k⟩
    exact ⟨θ.pushStable d h k,ext (θ.rel_mk h)⟩

theorem stable_of_lifts (liftAll : θ.Lifts) (d : InvCon a) (hd : θ ≤ d) :
    θ.QuotientStable d := by
    intro g x y e
    obtain ⟨f,hf⟩ := liftAll g
    obtain ⟨u,rfl⟩ := θ.mkQ_surjective x
    obtain ⟨v,rfl⟩ := θ.mkQ_surjective y
    rw [← hf,← hf]
    exact (θ.rel_mk hd _ _).mpr (d.stable f (e u v rfl rfl))

def push (liftAll : θ.Lifts) (d : InvCon a) (hd : θ ≤ d) :
    InvCon θ.quotientModel :=
  θ.pushStable d hd (θ.stable_of_lifts liftAll d hd)

@[simp] theorem pull_push (l : θ.Lifts) (d : InvCon a) (h : θ ≤ d) :
    θ.pull (θ.push l d h) = d := ext (θ.rel_mk h)

@[simp] theorem push_pull (l : θ.Lifts) (c : InvCon θ.quotientModel) :
    θ.push l (θ.pull c) (θ.le_pull c) = c := by
  apply ext
  intro x y
  obtain ⟨u,rfl⟩ := θ.mkQ_surjective x
  obtain ⟨v,rfl⟩ := θ.mkQ_surjective y
  exact θ.rel_mk (θ.le_pull c) u v

theorem correspondence (l : θ.Lifts) (d : InvCon a) :
    θ ≤ d ↔ ∃ c, θ.pull c = d :=
  ⟨fun h => ⟨θ.push l d h, θ.pull_push l d h⟩,by
    rintro ⟨c,rfl⟩
    exact θ.le_pull c⟩

/-- Every endomorphism of a quotient of a relatively free algebra lifts. -/
theorem free_lifts {X : Type u} (c : InvCon (Free.model T X)) : c.Lifts := by
  intro g
  obtain ⟨σ,hσ⟩ := Classical.skolem.mp (fun i : X =>
    c.mkQ_surjective (g (c.mkQ (Free.gen T i))))
  let f := Free.lift (Free.model T X) σ
  have e : c.mkQ.comp f = g.comp c.mkQ := Free.hom_ext hσ
  exact ⟨f,fun x => congrArg (fun h : Hom (Free.model T X) c.quotientModel => h x) e⟩

theorem term_lifts {X : Type u}
    (c : InvCon (Free.raw (inferInstance : Ops S (TermOn S X)))) : c.Lifts := by
  intro g
  obtain ⟨σ,hσ⟩ := Classical.skolem.mp (fun i : X =>
    c.mkQ_surjective (g (c.mkQ (TermOn.var i))))
  let f : Hom (Free.raw (inferInstance : Ops S (TermOn S X)))
      (Free.raw (inferInstance : Ops S (TermOn S X))) :=
    ⟨TermOn.eval σ, TermOn.eval_preserves σ⟩
  refine ⟨f, ?_⟩
  intro x
  induction x with
  | var i => exact hσ i
  | app op ts ih =>
    exact ((c.mkQ.comp f).map_op op ts).trans
      ((congrArg (@Ops.act S _ c.quotientModel.ops _ op) (funext ih)).trans
        ((g.comp c.mkQ).map_op op ts).symm)
end InvCon

def FCon.inv (c : FCon S) : InvCon (omegaTerms S) :=
  ⟨c.toCongruence,(FCon.endomorphism_iff _).mp c.invariant⟩
def InvCon.term (c : InvCon (omegaTerms S)) : FCon S :=
  ⟨c.toCongruence,(FCon.endomorphism_iff _).mpr c.stable⟩

end Equational
