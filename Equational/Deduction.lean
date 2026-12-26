import Equational.Core

/-!
# Terms on arbitrary generators and equational deduction

Each defining identity still has its original finite context. Substituting
terms for those variables lets the same theory act on any generator type.
The deduction rules include all substitution instances of the axioms.
Substitution in an entire derivation is then an admissible rule.
-/

namespace Equational

universe s u v w
variable {S : Nat → Type s} {X : Type u} {Y : Type v} {Z : Type w}
  {A : Type v} {B : Type w} {n : Nat}

/-- Finitary terms with variables ranging over an arbitrary type. -/
inductive TermOn (S : Nat → Type s) (X : Type u) where
  | var (x : X)
  | app {n : Nat} (f : S n) (args : Fin n → TermOn S X)

instance TermOn.ops : Ops S (TermOn S X) where
  act := TermOn.app

/-- Replace each variable of a defining term by a term on X. -/
def Term.instantiate (σ : Fin n → TermOn S X) (t : Term S n) : TermOn S X :=
  Equational.eval σ t

namespace TermOn

def eval [Ops S A] (ρ : X → A) : TermOn S X → A
  | .var x => ρ x
  | .app f ts => Ops.act f (fun j => eval ρ (ts j))

def subst (σ : X → TermOn S Y) (t : TermOn S X) : TermOn S Y := eval σ t

theorem eval_preserves [Ops S A] (ρ : X → A) : Preserves S (eval ρ : TermOn S X → A) :=
  fun {_} _ _ => rfl

theorem map_eval [Ops S A] [Ops S B] (h : A → B) (hh : Preserves S h)
    (ρ : X → A) (t : TermOn S X) : h (eval ρ t) = eval (h ∘ ρ) t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    exact (hh f (fun j => eval ρ (ts j))).trans (congrArg (Ops.act f) (funext ih))

theorem eval_instantiate [Ops S A] (ρ : X → A) (σ : Fin n → TermOn S X) (t : Term S n) :
    eval ρ (t.instantiate σ) = Equational.eval (eval ρ ∘ σ) t :=
  Equational.map_eval _ (eval_preserves ρ) σ t

theorem eval_subst {D : Type w} [Ops S D] (ρ : Y → D) (σ : X → TermOn S Y)
    (t : TermOn S X) : eval ρ (t.subst σ) = eval (eval ρ ∘ σ) t :=
  map_eval _ (eval_preserves ρ) σ t

@[simp] theorem subst_var (σ : X → TermOn S Y) (x : X) :
    (var x).subst σ = σ x := rfl

@[simp] theorem subst_id (t : TermOn S X) : t.subst var = t := by
  induction t with
  | var => rfl
  | app f ts ih => exact congrArg (app f) (funext ih)

theorem subst_subst (σ : X → TermOn S Y) (τ : Y → TermOn S Z) (t : TermOn S X) :
    (t.subst σ).subst τ = t.subst (subst τ ∘ σ) :=
  eval_subst τ σ t

theorem subst_instantiate (τ : X → TermOn S Y) (σ : Fin n → TermOn S X) (t : Term S n) :
    (t.instantiate σ).subst τ = t.instantiate (subst τ ∘ σ) :=
  eval_instantiate τ σ t

end TermOn

/-- Equational proofs, with arbitrary simultaneous instantiation of axioms. -/
inductive Derives {S : Nat → Type s} (T : Theory S) {X : Type u} :
    TermOn S X → TermOn S X → Prop where
  | axiom_ {n : Nat} {l r : Term S n} (e : T n l r) (σ : Fin n → TermOn S X) :
      Derives T (l.instantiate σ) (r.instantiate σ)
  | refl (t : TermOn S X) : Derives T t t
  | symm {p q : TermOn S X} : Derives T p q → Derives T q p
  | trans {p q r : TermOn S X} : Derives T p q → Derives T q r → Derives T p r
  | congr {n : Nat} (f : S n) {p q : Fin n → TermOn S X}
      (h : ∀ i, Derives T (p i) (q i)) : Derives T (.app f p) (.app f q)

namespace Derives
variable {T U : Theory S} {l r : TermOn S X}

/-- A proof remains valid after substituting terms in a new variable type. -/
theorem subst (d : Derives T l r) (σ : X → TermOn S Y) :
    Derives T (l.subst σ) (r.subst σ) := by
  induction d with
  | axiom_ e τ =>
    rw [TermOn.subst_instantiate, TermOn.subst_instantiate]
    exact .axiom_ e _
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact .congr f ih

theorem mono (d : Derives T l r) (incl : ∀ ⦃m a b⦄, T m a b → U m a b) :
    Derives U l r := by
  induction d with
  | axiom_ e τ => exact .axiom_ (incl e) τ
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact .congr f ih

/-- Every derivation is valid under every valuation in every model,
independently of the universes of the signature, variables and carrier. -/
theorem sound (d : Derives T l r) (a : Model T A) (ρ : X → A) :
    @TermOn.eval S X A a.ops ρ l = @TermOn.eval S X A a.ops ρ r := by
  letI := a.ops
  induction d with
  | axiom_ e τ =>
    rw [TermOn.eval_instantiate, TermOn.eval_instantiate]
    exact @Models.holds S T A a.ops a.laws _ _ _ e _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact congrArg (Ops.act f) (funext ih)

end Derives
end Equational
