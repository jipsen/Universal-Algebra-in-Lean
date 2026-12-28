/-!
# Products for all single-sorted finitary equational theories

An operation symbol of arity n belongs to S n. In particular, S 0 indexes
constants. We keep the universe of the signature independent of the carrier.
-/

namespace UniversalAlgebra
universe s u v w

class Ops (S : Nat → Type s) (A : Type u) where
  act : {n : Nat} → S n → (Fin n → A) → A

/-- Finitary syntax on arbitrary generators; finite contexts are a specialization. -/
inductive TermOn (S : Nat → Type s) (X : Type u) where
  | var (x : X)
  | app {n : Nat} (f : S n) (args : Fin n → TermOn S X)

abbrev Term (S : Nat → Type s) (m : Nat) := TermOn S (Fin m)

namespace Term
abbrev var {S : Nat → Type s} {m : Nat} (x : Fin m) : Term S m := TermOn.var x
abbrev app {S : Nat → Type s} {m n : Nat} (f : S n) (args : Fin n → Term S m) :
    Term S m := TermOn.app f args
end Term

namespace TermOn
variable {S : Nat → Type s} {X : Type u} {A : Type v}
instance ops : Ops S (TermOn S X) where
  act := TermOn.app

def eval [Ops S A] (ρ : X → A) : TermOn S X → A
  | .var x => ρ x
  | .app f ts => Ops.act f (fun j => eval ρ (ts j))
end TermOn

variable {S : Nat → Type s} {m : Nat} {A : Type u} {B : Type v}
abbrev eval [Ops S A] (ρ : Fin m → A) : Term S m → A := TermOn.eval ρ

-- T m l r says that l = r in m variables is an axiom of T.
abbrev Theory (S : Nat → Type s) := (m : Nat) → Term S m → Term S m → Prop

class Models {S : Nat → Type s} (T : Theory S) (A : Type u) [Ops S A] : Prop where
  holds : ∀ {m} {l r : Term S m}, T m l r → ∀ ρ : Fin m → A, eval ρ l = eval ρ r

variable {T : Theory S}

section Homomorphisms

def Preserves (S : Nat → Type s) [Ops S A] [Ops S B] (h : A → B) : Prop :=
  ∀ {n} (f : S n) (a : Fin n → A), h (Ops.act f a) = Ops.act f (h ∘ a)

variable [Ops S A] [Ops S B]

/-- Evaluation commutes with every operation-preserving map. -/
theorem TermOn.map_eval {X : Type w} (h : A → B) (hh : Preserves S h)
    (ρ : X → A) (t : TermOn S X) : h (TermOn.eval ρ t) = TermOn.eval (h ∘ ρ) t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    exact (hh f (fun j => TermOn.eval ρ (ts j))).trans (congrArg (Ops.act f) (funext ih))

theorem map_eval (h : A → B) (hh : Preserves S h) (ρ : Fin m → A) (t : Term S m) :
    h (eval ρ t) = eval (h ∘ ρ) t := TermOn.map_eval h hh ρ t

-- After applying any homomorphism into a model, each axiom holds.
-- For products, equality after every projection implies equality.
theorem map_identity [Models T B] (h : A → B) (hh : Preserves S h)
    {l r : Term S m} (e : T m l r) (ρ : Fin m → A) :
    h (eval ρ l) = h (eval ρ r) := by
  rw [map_eval h hh, map_eval h hh]
  exact Models.holds e (h ∘ ρ)
end Homomorphisms

-- Both projections preserve operations by definition.
instance prodOps [Ops S A] [Ops S B] : Ops S (A × B) where
  act f a := (Ops.act f (Prod.fst ∘ a), Ops.act f (Prod.snd ∘ a))

instance prodModels [Ops S A] [Ops S B] [Models T A] [Models T B] :
    Models T (A × B) where
  holds e ρ := Prod.ext
    (map_identity Prod.fst (fun {_} _ _ => rfl) e ρ)
    (map_identity Prod.snd (fun {_} _ _ => rfl) e ρ)

-- The carrier of this product lives in Type (max w u).
variable {ι : Type w} {X : ι → Type u}

instance piOps [∀ i, Ops S (X i)] : Ops S (∀ i, X i) where
  act f a i := Ops.act f (fun j => a j i)

instance piModels [∀ i, Ops S (X i)] [∀ i, Models T (X i)] :
    Models T (∀ i, X i) where
  holds e ρ := funext fun i =>
    map_identity (fun x => x i) (fun {_} _ _ => rfl) e ρ

/-- A model with fixed carrier, bundling the interpretation and its laws.
The interpretation is data, so several models can coexist on the same carrier. -/
structure Model {S : Nat → Type s} (T : Theory S) (A : Type u) where
  ops : Ops S A
  laws : @Models S T A ops

namespace Model

def prod (a : Model T A) (b : Model T B) : Model T (A × B) :=
  ⟨@prodOps S A B a.ops b.ops, @prodModels S A B T a.ops b.ops a.laws b.laws⟩

def pi (a : ∀ i, Model T (X i)) : Model T (∀ i, X i) :=
  ⟨@piOps S ι X (fun i => (a i).ops), @piModels S T ι X
    (fun i => (a i).ops) (fun i => (a i).laws)⟩

end Model
end UniversalAlgebra
