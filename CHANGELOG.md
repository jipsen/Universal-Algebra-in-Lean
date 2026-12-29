# Changelog

## v0.17.0 (unreleased)

The library uses subject folders and a shared declaration generator.
`quasiequational class` and `derive_quasiequational` handle conditional
identities. `quasivariety` declares models of an explicit list of clauses.
The earlier `quasi_class` spelling remains available.

### Migration from v0.16.0

1. Change the Lake dependency name from `equational` to `UniversalAlgebra`
   and run `lake update UniversalAlgebra`.
2. Replace the namespace prefix `Equational` with `UniversalAlgebra` in
   qualified names and `open` statements. Keep `equational class` and
   `derive_equational` unchanged.
3. Use `import UniversalAlgebra`, a [subject import](docs/Overview.md) or
   a canonical module from the table below. For example, replace
   `import Equational.HSP` with `import UniversalAlgebra.Variety.HSP`.
   The forwarding modules used during development have been removed.
4. For Mathlib adapters replace `Optional.` with `Adapters.` in the bridge
   package. Run the core audit with `lake env lean Tests/Audit.lean`.
5. Invoke Python tools as modules from the repository root. See the
   [finite computation guide](docs/Finite.md) for examples.

### Declaration names

| Previous | Current |
|---|---|
| `RCD` | `RelativelyCongruenceDistributive` |
| `RSI` | `RelativelySubdirectlyIrreducible` |
| `SC`, `ASC` | `StructurallyComplete`, `AlmostStructurallyComplete` |
| `EqPart`, `rankFree` | `EquationalPart`, `freeOfRank` |
| `Quasi.cones` | `IndexFilter.cones` |
| `uq`, `qu` | `universal_quasivariety`, `quasivariety_universal` |
| `uv`, `vu` | `universal_variety`, `variety_universal` |
| `qv`, `vq` | `quasivariety_variety`, `variety_quasivariety` |

### Library import map

Read the left column after `Equational.` (or the development prefix
`UniversalAlgebra.`). Read the right column after `UniversalAlgebra.`.
Imports whose suffix is unchanged are omitted.

| Previous suffix | Current suffix |
|---|---|
| `Algebraicity` | `Order.Algebraicity` |
| `Bridge` | `Basic.Bridge` |
| `Category` | `Morphism.Category` |
| `Closure` | `Basic.Closure` |
| `ClosureSystem` | `Order.ClosureSystem` |
| `Compactness` | `Logic.Compactness` |
| `CompleteOrder` | `Order.CompleteOrder` |
| `Compute` | `Finite.Compute` |
| `CongruenceLattice` | `Congruence.CongruenceLattice` |
| `Consequence` | `Logic.Consequence` |
| `Core` | `Basic.Core` |
| `Day` | `Malcev.Day` |
| `Deduction` | `Logic.Deduction` |
| `DeriveAlgebra` | `Derive.Algebra` |
| `DeriveFree` | `Derive.Free` |
| `DeriveInduction` | `Derive.Induction` |
| `DerivePresented` | `Derive.Presented` |
| `Downsets` | `Finite.Downsets` |
| `Duality` | `Variety.Duality` |
| `ElabSupport` | `Derive.ElabSupport` |
| `Enumeration` | `Finite.Enumeration` |
| `Extension.Export` | `Finite.HornExport` |
| `FactBasis` | `Order.FactBasis` |
| `Fast` | `Finite.Fast` |
| `FiniteAdmissibility` | `Admissibility.FiniteAdmissibility` |
| `FiniteGeneration` | `Congruence.FiniteGeneration` |
| `FiniteJonsson` | `Malcev.FiniteJonsson` |
| `FiniteSearch` | `Finite.FiniteSearch` |
| `FullyInvariant` | `Variety.FullyInvariant` |
| `Generate` | `Derive.Generate` |
| `HSOrder` | `Finite.HSOrder` |
| `HSP` | `Variety.HSP` |
| `Hom` | `Morphism.Hom` |
| `Horn.Declare` | `Derive.Horn` |
| `InvariantCongruence` | `Variety.InvariantCongruence` |
| `InvariantQuotient` | `Variety.InvariantQuotient` |
| `Irreducible` | `Subdirect.Irreducible` |
| `Isomorphism` | `Morphism.Isomorphism` |
| `JonssonLemma` | `Malcev.JonssonLemma` |
| `Maximal` | `Subdirect.Maximal` |
| `Permutability` | `Malcev.Permutability` |
| `Polarity` | `Order.Polarity` |
| `Presentation` | `Free.Presentation` |
| `Quasi` | `Quasivariety.Basic` |
| `QuasiCompact` | `Quasivariety.QuasiCompact` |
| `QuasiDeclare` | `Derive.Quasivariety` |
| `QuasiSearch` | `Finite.QuasiSearch` |
| `QuasiTheory` | `Quasivariety.QuasiTheory` |
| `Quotient` | `Congruence.Quotient` |
| `RCD` | `Relative.RCD` |
| `Reflect` | `Derive.Reflect` |
| `RelCon` | `Relative.RelCon` |
| `RelativeBasis` | `Variety.RelativeBasis` |
| `RelativeJonsson` | `Relative.RelativeJonsson` |
| `RelativePairs` | `Variety.RelativePairs` |
| `RelativeSI` | `Relative.RelativeSI` |
| `RelativeVariety` | `Relative.RelativeVariety` |
| `ResiduatedLattice` | `Structures.ResiduatedLattice` |
| `SICatalogue` | `Finite.SICatalogue` |
| `Signature` | `Basic.Signature` |
| `Subquotients` | `Finite.Subquotients` |
| `Subvariety` | `Variety.Subvariety` |
| `TableIO` | `Finite.TableIO` |
| `TermConditions` | `Malcev.TermConditions` |
| `Theory` | `Logic.Theory` |
| `Ultraproduct` | `ModelTheory.Ultraproduct` |

## v0.16.0

[Universal classes](docs/Universal.md) include disjunctive axioms,
representation, compactness, finite membership and the Mathlib translation.
[Archived release](https://doi.org/10.5281/zenodo.25731476).

## v0.15.0 migration notes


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
