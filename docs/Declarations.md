# From a Lean class to a theory

Import `UniversalAlgebra`. Declare operations before laws, using a single
universe-polymorphic carrier. An operation takes finitely many arguments
of the carrier type and returns an element. Constants have arity zero.
For relations the result is a proposition.

Choose a command from the [declaration table](../README.md#which-kind-of-class-do-you-need).
For a signature and list of clauses already expressed in Lean, use
`quasivariety` as in [PointRule](../Tests/Quasivariety/QuasiDevelopment.lean).

Use one derivation command per class. Inspect a presentation with
`#print_theory Band`. The output gives the arity of each operation and
the number of bound variables in each law. Use `Band.Term` and
`Band.Derives` for syntactic proofs and `Band.toModel` to interpret
the laws in a concrete instance.

The [Horn and universal commands](../UniversalAlgebra/Derive/Horn.lean) share
their elaborator. For either command, put quantified variables before
atomic premises. Use `False` for a denial.
