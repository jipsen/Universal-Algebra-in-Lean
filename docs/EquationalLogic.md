# Equational logic

To prove an equation, choose either a derivation from the axioms or
an argument valid in every model. [Consequence](../UniversalAlgebra/Logic/Consequence.lean)
connects them via `UniversalAlgebra.derives_iff_entails`.

1. [Deduction](../UniversalAlgebra/Logic/Deduction.lean) supplies the rules for
   manipulating terms. See [free bands](../Examples/Free/FreeBands.lean)
   for a proof using associativity, congruence and idempotence.
2. [Free algebras](../UniversalAlgebra/Free/Basic.lean) identify terms modulo
   provable equality. Evaluating variables at the generators gives the
   completeness argument. If derivability fails, `free_counterexample`
   supplies a counterexample.
3. [Compactness](../UniversalAlgebra/Logic/Compactness.lean) proves that an
   entailed equation already follows from finitely many axioms.

For generators subject to extra relations, see the
[presentation example](../Examples/Free/Presentation.lean).
