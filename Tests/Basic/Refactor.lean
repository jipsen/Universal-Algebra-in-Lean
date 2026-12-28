import UniversalAlgebra

namespace Tests.Refactor
open UniversalAlgebra UniversalAlgebra.Birkhoff UniversalAlgebra.CompleteOrder

variable {S : Nat → Type} {n : Nat}

example : Term S n = TermOn S (Fin n) := rfl
example : FCon S = InvCon (omegaTerms S) := rfl
example (K : ClassOf S) : 𝕍 K = ℍ (𝕊 (ℙ K)) := rfl

example (A : Alg S) (c : Quasi.Clause S) :
    Horn.Holds (Horn.ofAlgebra A) (Quasi.toHorn c) ↔ Quasi.Holds A c :=
  Quasi.holds_toHorn A c

example (T : Quasi.Clause S → Prop) (A : Alg S) (d e : Quasi.Rel T A) :
    d.toHorn ≤ e.toHorn ↔ d ≤ e := Quasi.Rel.toHorn_le d e

example (T : Quasi.Clause S → Prop) (A : Alg S) (d : Quasi.Rel T A) :
    Quasi.Rel.fromHorn d.toHorn = d := Quasi.Rel.from_toHorn d

-- Empty premise lists, zero-variable clauses (including empty carriers),
-- and lists with repeated premises are handled by the same syntax.
example (c : Quasi.Clause S) : Quasi.fromHorn (Quasi.toHorn c) = c :=
  Quasi.from_toHorn c

example {X Y : Type} (R : Horn.Polarity X Y) (p : X → Prop) :
    (R.span p).mem = R.cl p := rfl

example {X : Type} (C : PredicateClosure X) (p : X → Prop) (q : C.Closed) :
    C.generate p ≤ q ↔ ∀ x, p x → q.mem x :=
  PredicateClosure.generate_le p q

example (A : Alg S) (T : Quasi.Clause S → Prop) :
    Horn.Models (Quasi.toTheory T) (Horn.ofAlgebra A) ↔ Quasi.ModelsOf T A :=
  Quasi.models_toHorn A T

end Tests.Refactor
