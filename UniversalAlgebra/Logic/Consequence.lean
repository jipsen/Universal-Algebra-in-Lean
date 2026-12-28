import UniversalAlgebra.Logic.Theory
import UniversalAlgebra.Free.Basic
import UniversalAlgebra.Basic.Bridge

/-!
# Equational consequence and free maps

Semantic consequence tests the carrier universe containing the term quotient.
This suffices for arbitrary carrier universes by completeness and soundness.
The canonical valuation in a single free model witnesses every failure.
-/

namespace UniversalAlgebra

universe s u v w z
variable {S : Nat → Type s} {T : Theory S} {X : Type u}
  {Y : Type v} {Z : Type w} {A : Type v} {B : Type z} {p q : TermOn S X}

/-- Semantic validity in every model of the specified size. -/
def Entails (T : Theory S) {X : Type u} (p q : TermOn S X) : Prop :=
  ∀ {A : Type (max s u)} (a : Model T A) (ρ : X → A),
    @TermOn.eval S X A a.ops ρ p = @TermOn.eval S X A a.ops ρ q

theorem Derives.entails (d : Derives T p q) : Entails T p q :=
  fun {_} a ρ => d.sound a ρ

/-- Birkhoff completeness for equational logic. Interpret each variable by
its class in the term quotient and use effectiveness of that quotient. -/
theorem Entails.complete (h : Entails T p q) : Derives T p q := by
  apply (Free.ofTerm_eq T).mp
  simpa only [Free.eval_gen] using h (Free.model T X) (Free.gen T)

theorem derives_iff_entails : Derives T p q ↔ Entails T p q :=
  ⟨Derives.entails, Entails.complete⟩

theorem Entails.inModel (h : Entails T p q) (a : Model T A) (ρ : X → A) :
    @TermOn.eval S X A a.ops ρ p = @TermOn.eval S X A a.ops ρ q :=
  h.complete.sound a ρ

/-- A non-derivable pair is separated by the canonical valuation. -/
theorem free_counterexample (h : ¬ Derives T p q) :
    @TermOn.eval S X _ (Free.model T X).ops (Free.gen T) p ≠
    @TermOn.eval S X _ (Free.model T X).ops (Free.gen T) q := by
  rw [Free.eval_gen, Free.eval_gen]
  exact fun e => h ((Free.ofTerm_eq T).mp e)

/-- In the original finite-variable syntax, membership in the deductive
closure is equivalent to validity in all models in the signature universe. -/
theorem Theory.closure_iff (T : Theory S) {n : Nat} (l r : Term S n) :
    Theory.closure T n l r ↔ ∀ {A : Type s} (a : Model T A) (ρ : Fin n → A),
      @eval S n A a.ops ρ l = @eval S n A a.ops ρ r := by
  unfold Theory.closure
  rw [derives_iff_entails]
  constructor
  · intro h A a ρ
    letI := a.ops
    have e := h a ρ
    rw [TermOn.eval_instantiate, TermOn.eval_instantiate] at e
    exact e
  · intro h A a ρ
    letI := a.ops
    rw [TermOn.eval_instantiate, TermOn.eval_instantiate]
    exact h a ρ

/-- Equality of finite-context consequences is equivalent to equality of
model classes, with the *same* operations on each carrier. -/
theorem Theory.closure_eq_iff {U : Theory S} :
    Theory.closure T = Theory.closure U ↔
    ∀ (A : Type s) (o : Ops S A), @Models S T A o ↔ @Models S U A o := by
  constructor
  · intro e A o
    letI := o
    rw [← Theory.models_closure_iff T A, ← Theory.models_closure_iff U A, e]
  · intro e
    funext n l r
    apply propext
    rw [Theory.closure_iff, Theory.closure_iff]
    exact ⟨fun h {_} a ρ => h ⟨a.ops, (e _ a.ops).mpr a.laws⟩ ρ,
      fun h {_} a ρ => h ⟨a.ops, (e _ a.ops).mp a.laws⟩ ρ⟩


namespace Free

def algebra (T : Theory S) (X : Type u) : Algebra T := ⟨Free T X, model T X⟩

/-- The map on free algebras induced by a map of generator types. -/
def map (T : Theory S) (g : X → Y) : Hom (model T X) (model T Y) :=
  lift (model T Y) (gen T ∘ g)

@[simp] theorem map_gen (T : Theory S) (g : X → Y) (x : X) :
    map T g (gen T x) = gen T (g x) := rfl

@[simp] theorem map_id (T : Theory S) (X : Type u) :
    map T (id : X → X) = Hom.id (model T X) := hom_ext fun _ => rfl

theorem map_comp (T : Theory S) (h : Y → Z) (g : X → Y) :
    map T (h ∘ g) = (map T h).comp (map T g) := hom_ext fun _ => rfl

-- The two naturality equations for extension of valuations.
theorem comp_lift {a : Model T A} {b : Model T B} (f : Hom a b) (ρ : X → A) :
    f.comp (lift a ρ) = lift b (f.toFun ∘ ρ) := hom_ext fun _ => rfl

theorem lift_comp_map (b : Model T B) (ρ : Y → B) (g : X → Y) :
    (lift b ρ).comp (map T g) = lift b (ρ ∘ g) := hom_ext fun _ => rfl

/-- Interpret simultaneous substitution as extension between free algebras. -/
theorem ofTerm_subst (T : Theory S) (σ : X → TermOn S Y) (t : TermOn S X) :
    ofTerm T (t.subst σ) =
      lift (model T Y) (ofTerm T ∘ σ) (ofTerm T t) := by
  letI := (model T Y).ops
  rw [← eval_gen T (t.subst σ), TermOn.eval_subst, lift_ofTerm]
  exact congrArg (fun ρ => TermOn.eval ρ t) (funext fun x => eval_gen T (σ x))

/-- The object free on no generators is initial, whether or not it is inhabited. -/
def initialMap (a : Model T A) : Hom (model T Empty) a := lift a Empty.elim

theorem initial_unique (a : Model T A) (f : Hom (model T Empty) a) :
    f = initialMap a := hom_ext (fun x => nomatch x)

end Free

namespace Representation
variable {S₀ : Nat → Type} {U : Theory S₀} {C : Type u → Sort v}

/-- Specialize the semantics to ordinary class records on carriers in the
generator universe. The class and model presentations give the same truth values. -/
def Valid (R : Representation C U) {X : Type u} (l r : TermOn S₀ X) : Prop :=
  ∀ {A : Type u} (a : C A) (ρ : X → A),
    @TermOn.eval S₀ X A (R.toModel a).ops ρ l =
      @TermOn.eval S₀ X A (R.toModel a).ops ρ r

theorem valid_iff (R : Representation C U) {X : Type u} {l r : TermOn S₀ X} :
    R.Valid l r ↔ Entails U l r := by
  constructor
  · intro h A a ρ
    letI := a.ops
    have e := h (R.ofModel a) ρ
    rw [R.to_of] at e
    exact e
  · exact fun h {_} a ρ => h (R.toModel a) ρ

end Representation
end UniversalAlgebra

namespace UniversalAlgebra.Free

/-- The same extensionality principle after transporting the free structure
to an ordinary Lean class and back. -/
theorem hom_ext_of_eq {S : Nat → Type s} {T : Theory S} {X : Type u} {A : Type v}
    {a : Model T (Free T X)} (e : a = model T X)
    {b : Model T A} {f g : Hom a b} (h : ∀ x, f (gen T x) = g (gen T x)) :
    f = g := by
  subst a
  exact hom_ext h

theorem ofTerm_subst_of_eq {S : Nat → Type s} {T : Theory S} {X : Type u} {Y : Type v}
    {a : Model T (Free T Y)} (e : a = model T Y) (σ : X → TermOn S Y) (p : TermOn S X) :
    ofTerm T (p.subst σ) = lift a (ofTerm T ∘ σ) (ofTerm T p) := by
  subst a
  exact ofTerm_subst T σ p

theorem eval_gen_of_eq {S : Nat → Type s} {T : Theory S} {X : Type u}
    {a : Model T (Free T X)} (e : a = model T X) (p : TermOn S X) :
    @TermOn.eval S X _ a.ops (gen T) p = ofTerm T p := by
  subst a
  exact eval_gen T p

end UniversalAlgebra.Free
