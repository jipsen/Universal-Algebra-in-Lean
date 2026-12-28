import UniversalAlgebra.Basic.Core

/-!
# Subalgebras and homomorphic images

Every theorem applies to any signature and any set of identities.
The image argument only needs to lift a finite tuple of variables, so even
for an infinite theory it needs no choice principle.
-/

namespace UniversalAlgebra

universe s u v
variable {S : Nat → Type s} {T : Theory S} {A : Type u} {B : Type v}

section Transfer
variable [Ops S A] [Ops S B]

/-- An algebra embedding into a model of `T` is a model of `T`. -/
theorem Models.of_injective [Models T B] (h : A → B) (hh : Preserves S h)
    (inj : ∀ ⦃x y⦄, h x = h y → x = y) : Models T A where
  holds e ρ := inj (map_identity h hh e ρ)

-- Choose preimages for just the variables of one equation.
theorem liftTuple (h : A → B) (onto : ∀ y, ∃ x, h x = y)
    {m : Nat} (ρ : Fin m → B) : ∃ σ : Fin m → A, h ∘ σ = ρ := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, funext fun i => nomatch i⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := onto (ρ 0)
    obtain ⟨σ, hσ⟩ := ih (fun i => ρ i.succ)
    refine ⟨Fin.cases x σ, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact congrFun hσ j

/-- A surjective homomorphism carries the identities of its domain to its codomain. -/
theorem Models.of_surjective [Models T A] (h : A → B) (hh : Preserves S h)
    (onto : ∀ y, ∃ x, h x = y) : Models T B where
  holds e ρ := by
    obtain ⟨σ, rfl⟩ := liftTuple h onto ρ
    rw [← map_eval h hh, ← map_eval h hh]
    exact congrArg h (Models.holds e σ)

end Transfer

/-- A predicate closed under all basic operations, including all constants. -/
def Closed (S : Nat → Type s) [Ops S A] (P : A → Prop) : Prop :=
  ∀ {n} (f : S n) (a : Fin n → A), (∀ i, P (a i)) → P (Ops.act f a)

namespace Closed
variable [Ops S A] {P : A → Prop}

/-- Restriction to the subtype. Use `letI := hp.ops` for local instance search. -/
abbrev ops (hp : Closed S P) : Ops S (Subtype P) where
  act f a := ⟨Ops.act f (Subtype.val ∘ a), hp f _ (fun i => (a i).property)⟩

/-- The inclusion of the subalgebra preserves operations by construction. -/
theorem preserves (hp : Closed S P) :
    letI := hp.ops
    Preserves S (Subtype.val : Subtype P → A) := by
  intro n f a
  rfl

/-- Every subalgebra inherits its ambient identities. -/
theorem models [Models T A] (hp : Closed S P) :
    @Models S T (Subtype P) hp.ops := by
  letI := hp.ops
  exact Models.of_injective Subtype.val hp.preserves (fun _ _ h => Subtype.ext h)

end Closed

namespace Model

/-- Restrict a model to a closed predicate, keeping all operations explicit. -/
def sub (a : Model T A) (P : A → Prop) (hp : @Closed A S a.ops P) :
    Model T (Subtype P) := by
  letI := a.ops
  letI := a.laws
  exact ⟨hp.ops, hp.models⟩

/-- Given operations on the target, transfer the laws along an onto homomorphism. -/
def image (a : Model T A) (ops : Ops S B) (h : A → B)
    (hh : @Preserves A B S a.ops ops h) (onto : ∀ y, ∃ x, h x = y) : Model T B := by
  letI := a.ops
  letI := a.laws
  letI := ops
  exact ⟨ops, Models.of_surjective h hh onto⟩

end Model
end UniversalAlgebra
