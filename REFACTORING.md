# Foundation consolidation (0.15.0 development)

This is a source/API refactoring of the Lean 4.37.1 library, not a new
Zenodo release. The published v0.14.1 remains citable at its existing DOI.

| Area | Common foundation | Specialized interfaces |
|---|---|---|
| Class operators | `ℍ`, `𝕊`, `ℙ`, `𝕍` in HSP | Birkhoff theorem and existing mathematical results |
| Terms | `TermOn S X`, one evaluation and substitution operation | `Term S n := TermOn S (Fin n)` |
| Invariance | `InvCon`, one complete order and generated congruence | `FCon S := InvCon (omegaTerms S)` |
| Algebraic lattices | `FactBasis`, compact generation, CMI separation | Pair-based, fully invariant, relative and mixed Horn congruences |
| Closure | `CompleteOrder`, `PredicateClosure`, `Polarity` | Satisfaction polarities, formal concepts and residuated frames |
| Horn syntax | `Signature`, `Fact`, `PositiveClause` and its semantics | Quasi equations and mixed positive Horn clauses |
| Computation | `Enum`, `Slot`, `slots`, `ElabSupport` | Finite tables, diagrams and declaration elaborators |

## Migration

* Replace `Birkhoff.H`, `Sub`, `P`, `HSP` by `ℍ`, `𝕊`, `ℙ`, `𝕍`.
  The theorem `Birkhoff.hsp` keeps its name. Use `𝕍` instead of
  `variety_generated`, and `h_models`, `s_models`, `p_models` instead
  of the uppercase versions.
* `Term.var` and `Term.app` still elaborate; induction uses `TermOn`'s
  recursor. Proofs unfolding evaluation may need `TermOn.eval`.
* Fully invariant congruences no longer need the conversions `FCon.inv`
  and `InvCon.term`. Use the shared `toCongruence` projection. The
  substitution-invariance theorem `FCon.invariant` remains available.
* Both quasi and Horn positive clauses have `premises` (formerly
  `Quasi.Clause.assumptions`); use `PositiveClause.mk` with named type
  information where inference needs it. Existing `quasi_id` and class
  declaration commands continue to work.
* The generic polarity is in `Equational.Polarity` and the complete order
  in `Equational.CompleteOrder`. The old import paths still bring them
  into scope. Horn finite slots now live in `Equational.Search`.

## Equality-only and mixed Horn theories

`Equational.Horn.Algebraic` proves mutually inverse translations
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
remains a separate optional package. No enumerated catalogue or published
release metadata is changed.
