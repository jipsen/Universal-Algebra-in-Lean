# From a Lean class to a theory

Import `UniversalAlgebra`. Declare operations before laws, using a single
universe-polymorphic carrier. An operation takes finitely many arguments
of the carrier type and returns an element. Constants have arity zero.
For relations the result is a proposition.

| Starting point | Command | Example |
|---|---|---|
| Equations | `equational class` | [Bands](../Examples/Basic/Bands.lean) |
| Existing class needing product instances | `derive_equational` | [Ordered groups](../Examples/Ordered/OrderedGroups.lean) |
| Existing class with both product instances | `derive_theory` | [Generator](../UniversalAlgebra/Derive/Generate.lean) |
| Equations imply an equation | `quasiequational class` or `derive_quasiequational` | [Left cancellation](../Examples/Basic/Cancellation.lean) |
| Explicit signature and clause list | `quasivariety` | [PointRule](../Tests/Quasivariety/QuasiDevelopment.lean) |
| At most one conclusion | `horn class` or `derive_horn` | [Directed graphs](Horn.md) |
| Disjunctions of conclusions | `universal class` or `derive_universal` | [Selector](../Examples/Universal/Selector.lean) |

Use one derivation command per class. Inspect a presentation with
`#print_theory Band`. The output gives the arity of each operation and
the number of bound variables in each law. Use `Band.Term` and
`Band.Derives` for syntactic proofs and `Band.toModel` to interpret
the laws in a concrete instance.

The [Horn and universal commands](../UniversalAlgebra/Derive/Horn.lean) share
their elaborator. For either command, put quantified variables before
atomic premises. Use `False` for a denial.
