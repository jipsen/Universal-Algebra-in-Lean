import UniversalAlgebra.Basic.Core

namespace UniversalAlgebra
universe u a
/-- Shared syntax for universally quantified positive implications. -/
structure PositiveClause (Atom : Nat → Type u) where
  n : Nat
  premises : List (Atom n)
  goal : Atom n

/-- Semantics shared by equality-only and mixed positive clauses. -/
def PositiveClause.Holds {Atom : Nat → Type u} (c : PositiveClause Atom)
    (A : Type a) (sat : ∀ {n}, (Fin n → A) → Atom n → Prop) : Prop :=
  ∀ ρ : Fin c.n → A, (∀ p ∈ c.premises, sat ρ p) → sat ρ c.goal

namespace Horn
universe s r v w
structure Signature where
  Func : Nat → Type s
  Rel : Nat → Type r

def algebraic (S : Nat → Type s) : Signature.{s,0} := ⟨S,fun _ => Empty⟩

variable {L : Signature.{s,r}} {X : Type u} {Y : Type v} {Z : Type w}
inductive Fact (L : Signature.{s,r}) (X : Type u) where
  | eq (x y : X)
  | rel {k} (p : L.Rel k) (args : Fin k → X)

def Fact.map (f : X → Y) : Fact L X → Fact L Y
  | .eq x y => .eq (f x) (f y)
  | .rel p t => .rel p (f ∘ t)

@[simp] theorem Fact.map_map (f : X → Y) (g : Y → Z) (a : Fact L X) :
    (a.map f).map g = a.map (g ∘ f) := by cases a <;> rfl
@[simp] theorem Fact.map_id (a : Fact L X) : a.map id = a := by cases a <;> rfl

abbrev Atom (L : Signature) (n : Nat) := Fact L (Term L.Func n)
end Horn
end UniversalAlgebra
