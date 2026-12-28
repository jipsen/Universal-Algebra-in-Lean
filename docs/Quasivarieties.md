# Quasivarieties and relative algebra

Import `Equational.Quasivariety` for quasi-equations and
`Equational.Relative` for relative structure theory. A quasi-equation
has finitely many equational premises and a single equational conclusion.
With no premises it is an identity.

[Quasi.generated](../Equational/Quasivariety/Basic.lean) identifies
𝕊 ℙ ℙᵤ K with the models of the quasi-equations valid in K.
For a theory T, a congruence is relative to T exactly when its quotient
models T. [RelCon](../Equational/Relative/RelCon.lean) provides this
criterion and the least relative congruence containing a given set of pairs.

Continue with [relative subdirect irreducibility](../Equational/Relative/RelativeSI.lean),
[relative Jónsson lemmas](../Equational/Relative/RelativeJonsson.lean)
or [admissibility](../Equational/Admissibility/Basic.lean).
For relation symbols and denials see [Horn theories](Horn.md).
