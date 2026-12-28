import UniversalAlgebra.Logic.Deduction

/-!
# Deductively closed theories

A theory is a predicate on pairs of terms in a finite context. Its closure
collects every provable identity in each such context. The cut theorem lets
a proof reuse any stock of previously derived identities as axioms.
-/

namespace UniversalAlgebra

universe s u
variable {S : Nat → Type s} {T U : Theory S} {X : Type u}

/-- The set of all finite-context consequences of T. -/
def Theory.closure (T : Theory S) : Theory S :=
  fun _ l r => Derives T (l.instantiate TermOn.var) (r.instantiate TermOn.var)

theorem Theory.extensive (T : Theory S) ⦃n l r⦄ (e : T n l r) : closure T n l r :=
  Derives.axiom_ e TermOn.var

theorem Theory.monotone (incl : ∀ ⦃n l r⦄, T n l r → U n l r) ⦃n l r⦄
    (d : closure T n l r) : closure U n l r :=
  Derives.mono d incl

/-- A proof of a finite-context identity can be instantiated on any generators. -/
theorem Theory.instantiate {n : Nat} {l r : Term S n} (d : closure T n l r)
    (σ : Fin n → TermOn S X) : Derives T (l.instantiate σ) (r.instantiate σ) := by
  have h := Derives.subst d σ
  rw [TermOn.subst_instantiate, TermOn.subst_instantiate] at h
  exact h

/-- Replace each axiom used in a proof by a derivation from another theory. -/
theorem Derives.cut {l r : TermOn S X} (d : Derives T l r)
    (incl : ∀ ⦃n l r⦄, T n l r → Theory.closure U n l r) : Derives U l r := by
  induction d with
  | axiom_ e σ => exact Theory.instantiate (incl e) σ
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact .congr f ih

theorem Theory.idempotent (T : Theory S) : closure (closure T) = closure T := by
  funext n l r
  exact propext ⟨fun d => Derives.cut d (fun ⦃_ _ _⦄ e => e), fun d => extensive (closure T) d⟩

/-- Passing to deductive closure leaves the class of models unchanged. -/
theorem Theory.models_closure_iff (T : Theory S) (A : Type u) [a : Ops S A] :
    Models (closure T) A ↔ Models T A := by
  constructor
  · intro h
    exact ⟨fun {_ _ _} e => @Models.holds _ _ _ a h _ _ _ (extensive T e)⟩
  · intro h
    constructor
    intro n l r d ρ
    have eq := Derives.sound d (⟨a, h⟩ : Model T A) ρ
    rw [TermOn.eval_instantiate, TermOn.eval_instantiate] at eq
    exact eq

end UniversalAlgebra
