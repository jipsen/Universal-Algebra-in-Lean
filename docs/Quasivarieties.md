# Quasivarieties and relative algebra

Import `UniversalAlgebra.Quasivariety` for quasi-equations and
`UniversalAlgebra.Relative` for relative structure theory. A quasi-equation
has finitely many equational premises and a single equational conclusion.
With no premises it is an identity.

## Declare a quasiequational class

A left-cancellative semigroup combines an ordinary identity with a conditional law.
Lean supplies the multiplication notation through the inherited `Mul` instance.

```lean
import UniversalAlgebra.Quasivariety
universe u

quasiequational class LeftCancellativeSemigroup (A : Type u) extends Mul A where
  assoc (x y z : A) : x * y * z = x * (y * z)
  cancel (x y z : A) : x * y = x * z → y = z

#check LeftCancellativeSemigroup.laws
#check LeftCancellativeSemigroup.models
#check LeftCancellativeSemigroup.roundtrip
#check LeftCancellativeSemigroup.axiomatized
```

For an existing Lean class `C`, use `derive_quasiequational C`.
Declare operations before laws and quantify carrier variables before the
premises. Write several premises as `p → q → r`, where each expression
is an equation on the carrier. For relations or a conclusion of `False`,
use `horn class`. For disjunctive conclusions, use `universal class`.

| Generated names for `C` | Purpose |
|---|---|
| `C.Func`, `C.sig` | Arity-indexed operation symbols and the resulting signature |
| `C.laws`, `C.theory` | List of quasi-equations and its membership predicate |
| `C.toAlg`, `C.models`, `C.ofAlg`, `C.roundtrip` | Convert instances to algebras satisfying the theory and back, in any carrier universe |
| `C.modelsOf`, `C.axiomatized` | Class of models with carriers in `Type` and proof that ℚ fixes it |
| `C.relative`, `C.subclasses`, `C.complete` | Relative congruences, subquasivarieties and completeness |
| `C.check` | Decide membership for a finite table |

See the [worked example](../Examples/Basic/Cancellation.lean) and
[finite tests](../Tests/Quasivariety/Declarations.lean).

## Start from an explicit signature

Use `quasivariety K over S with_laws L` when you already have a signature
and a list of clauses. This defines the model predicate `K` directly.
The original spelling `quasi_class` remains an alias. See
[PointRule](../Tests/Quasivariety/QuasiDevelopment.lean).

## Representation and relative congruences

[Quasi.generated](../UniversalAlgebra/Quasivariety/Basic.lean) identifies
𝕊 ℙ ℙᵤ K with the models of the quasi-equations valid in K.
For a theory T, a congruence is relative to T exactly when its quotient
models T. [RelCon](../UniversalAlgebra/Relative/RelCon.lean) provides this
criterion and the least relative congruence containing a given set of pairs.

Continue with [relative subdirect irreducibility](../UniversalAlgebra/Relative/RelativeSI.lean),
[relative Jónsson lemmas](../UniversalAlgebra/Relative/RelativeJonsson.lean)
or [admissibility](../UniversalAlgebra/Admissibility/Basic.lean).
For relation symbols and denials see [Horn theories](Horn.md).
