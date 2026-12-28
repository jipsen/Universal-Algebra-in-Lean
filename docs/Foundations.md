# Shared foundations

| Area | Common foundation | Specialized interfaces |
|---|---|---|
| Class operators | `ℍ`, `𝕊`, `ℙ`, `𝕍` in HSP | Birkhoff theorem and existing mathematical results |
| Terms | `TermOn S X`, one evaluation and substitution operation | `Term S n := TermOn S (Fin n)` |
| Invariance | `InvCon`, one complete order and generated congruence | `FCon S := InvCon (omegaTerms S)` |
| Algebraic lattices | `FactBasis`, compact generation, CMI separation | Pair-based, fully invariant, relative and mixed Horn congruences |
| Closure | `CompleteOrder`, `PredicateClosure`, `Polarity` | Satisfaction polarities, formal concepts and residuated frames |
| Horn syntax | `Signature`, `Fact`, `PositiveClause` and its semantics | Quasi equations and mixed positive Horn clauses |
| Computation | `Enum`, `Slot`, `slots`, `ElabSupport` | Finite tables, diagrams and declaration elaborators |

## Shared proof techniques

- [Closure operators](../UniversalAlgebra/Order/ClosureSystem.lean) satisfy
  `PredicateClosure.absorb`. If C ≤ D pointwise, then C(D(K)) = D(C(K)) = D(K).
  The [class hierarchy](../UniversalAlgebra/Universal/Hierarchy.lean) applies
  this to 𝕌 ≤ ℚ ≤ 𝕍.
- [Finite diagrams](../UniversalAlgebra/ModelTheory/Ultraproduct.lean) use
  `IndexFilter.realizeDiagram` to choose witnesses that satisfy each row on
  an ultrafilter-large set. [diagramHom](../UniversalAlgebra/Horn/Diagram.lean)
  assembles the homomorphism. One negative fact suffices for separation.
  The [universal representation](../UniversalAlgebra/Universal/Representation.lean)
  handles all negative facts simultaneously to obtain an embedding.
- [coordinate_ultra](../UniversalAlgebra/Malcev/JonssonLemma.lean) needs
  primeness only for pairs of coordinate kernels. Both the ordinary and
  [relative](../UniversalAlgebra/Relative/RelativeJonsson.lean) Jónsson
  lemmas establish that hypothesis in their own congruence lattices.

## Equality-only and mixed Horn theories

`UniversalAlgebra.Horn.Algebraic` proves mutually inverse translations
`Quasi.toHorn` and `Quasi.fromHorn`, preservation of satisfaction and
model classes, and mutually inverse order-preserving translations of
relative congruences. This is a formal comparison, not merely a naming
convention. The original operation-family interface `S : Nat → Type u`
is retained; `Horn.algebraic S` inserts the empty relation family.
Equality-only pairs remain convenient for specialized computation.
Denials remain separate from positive clauses, since their conclusions
are false rather than atoms.

## Deliberate boundaries

The specialized equational, quasi-equational and mixed Horn quotient and
deduction proofs are retained where their representations differ; the
translation allows future reuse without a wholesale breaking rewrite.
The public variety/theory structures are retained for their named
projections. The generic closure system supplies the actual concept
lattice and satisfaction Galois connections. Mathlib interoperability
remains a separate optional package. The enumerated catalogues are unchanged.
