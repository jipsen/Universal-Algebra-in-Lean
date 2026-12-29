# Universal classes in Lean 4

Import `UniversalAlgebra.Universal` or `UniversalAlgebra`. Open `UniversalAlgebra.Horn` for mixed
signatures. The existing `Horn.Universal` describes universal **Horn** theories.
The namespace `Horn.UC` allows multiple conclusions. In both settings
substructures include isomorphic copies and embeddings reflect relations.

## Declaring a class

```lean
import UniversalAlgebra.Universal
open UniversalAlgebra.Horn
universe u

universal class Selector (X : Type u) where
  choose : X → X → X
  selects (x y : X) : choose x y = x ∨ choose x y = y

#check Selector.laws
#check Selector.models
#check Selector.roundtrip
#check Selector.universal_fixed
```

Use `derive_universal Selector` instead after an ordinary class declaration.
Declare operations and relations before axioms. Quantify carrier variables
before atomic premises. The conclusion can be an atom, a right-associated
disjunction of atoms, or `False`. The generator builds a signature, clause
list, theory, conversions to and from structures, a model proof, a round-trip
proof and a fixed-point theorem for small carriers. For more general Boolean
matrices, use `UC.QF.clauses`. Normalization can grow exponentially.

## Mathematical guide

| Topic | Checked declarations | Source |
|---|---|---|
| Clauses | `UniversalClause`, `UC.At`, `UC.Holds`, `UC.Models`, `UC.Laws`, `positive_iff`, `denial_iff` | [Basic](../UniversalAlgebra/Universal/Basic.lean) |
| Normal form | `UC.QF.embedding`, `UC.QF.clauses_correct` | [Normal form](../UniversalAlgebra/Universal/NormalForm.lean) |
| Łoś’s theorem | `UC.los_at`, `UC.ultra_holds`, `UC.los_holds` | [Basic](../UniversalAlgebra/Universal/Basic.lean) |
| Representation | `UC.localMap`, `UC.representation`, `UC.generated` | [Representation](../UniversalAlgebra/Universal/Representation.lean) |
| Closure | `extensive`, `monotone`, `idempotent`, `least`, `fixed`, `closed_iff` in UC | [Representation](../UniversalAlgebra/Universal/Representation.lean) |
| Theory lattice | `UC.UniversalClass`, `UC.ClosedTheory`, `UC.duality`, `UC.compactness`, `UC.algebraic`, `UC.dually_algebraic` | [Lattice](../UniversalAlgebra/Universal/Lattice.lean) |
| Class hierarchy | `UC.le_horn`, `UC.le_quasi`, `Birkhoff.universal_iff`, [six absorption identities](../Tests/Universal/Absorption.lean) | [Hierarchy](../UniversalAlgebra/Universal/Hierarchy.lean) |
| Membership | `Finite.universalTest`, `theoryTest`, `embedTest`, `universal_iff`, `membership` | [Finite search](../UniversalAlgebra/Universal/Finite.lean) |
| Examples | `UC.Chain`, `UC.Conservative`, `UC.ResiduatedChain`, `UC.conservative_not_horn` | [Examples](../UniversalAlgebra/Universal/Examples.lean) |
| Declarations | `universal class`, `derive_universal` | [Declaration generator](../UniversalAlgebra/Derive/Horn.lean) |
| Mathlib | `universalFormula`, `universal_correct`, `universalTheory`, `universalTheory_correct` | [Optional Mathlib bridge](../MathlibBridge/Bridge.lean) |

## Why a single ultraproduct suffices

A clause states that if all premises hold, at least one conclusion holds.
An empty conclusion list expresses a denial. For each finite list of true
operation and relation rows and each finite list of false ground facts,
`localMap` finds one map into a member of the generating class satisfying
both lists simultaneously. Otherwise that finite diagram yields a separating
universal clause. An ultrafilter containing the cones of these lists gives
a single embedding. Thus 𝕌 K = 𝕊 (ℙᵤ K) = UC.Models (UC.Laws K).

For signatures with symbol universes s and r, the representation and
compactness theorems use carriers in Type (max s r u). This accommodates
the index sets of finite diagrams and finite sets of axioms.

Empty carriers are allowed. A single empty factor can make the underlying
direct product empty even when the other factors form an ultrafilter-large
set. The matrix equivalence holds for represented tuples. Preservation of
universal sentences needs no extra assumption. The converse in
`los_holds` takes a tuple in each factor, automatic at arity zero.
In the compactness proof each countermodel supplies its own violating tuple.

## Finite membership

For a finite input structure in a finite signature, `Finite.universal_iff`
reduces membership in 𝕌 K to embeddability into one member of K, even
when K is infinite. Given a list of finite tables, `Finite.membership`
decides this proposition by exhaustive search. It tests injectivity and
relation reflection. [Regression tests](../Tests/Universal/Universal.lean) include
empty carriers, an empty generating family, nullary denials, and graphs
with a bijective homomorphism that fails to be an embedding.

For a finite family of finite algebras, `Birkhoff.finite_universal` proves
𝕌 K = 𝕊 K without requiring a finite signature. The algebraic API uses
`Birkhoff.𝕌`, `Quasi.ℚ` and `Birkhoff.𝕍`.
