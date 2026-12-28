# Library map

Start with `import UniversalAlgebra` to load the library. Each row below also
works as a selective import. For example, `import UniversalAlgebra.Variety`
loads the variety theorems and their dependencies. For just Birkhoff’s
theorem, use `import UniversalAlgebra.Variety.HSP`.

| Module after `UniversalAlgebra.` | Where to start |
|---|---|
| [Basic](../UniversalAlgebra/Basic.lean) | Signatures, algebras, subalgebras and the class–model correspondence |
| [Morphism](../UniversalAlgebra/Morphism.lean) | Homomorphisms, isomorphisms and categories |
| [Congruence](../UniversalAlgebra/Congruence.lean) | Quotients, congruence lattices and finite generation |
| [Free](../UniversalAlgebra/Free.lean) and [Logic](../UniversalAlgebra/Logic.lean) | [Derivations, free models and completeness](EquationalLogic.md) |
| [Order](../UniversalAlgebra/Order.lean) | [Shared foundations](Foundations.md) for complete orders, closure systems and polarities |
| [Variety](../UniversalAlgebra/Variety.lean) | [HSP, subvarieties and finite bases](Varieties.md) |
| [Quasivariety](../UniversalAlgebra/Quasivariety.lean) and [Relative](../UniversalAlgebra/Relative.lean) | [Quasi-equations and relative congruences](Quasivarieties.md) |
| [Horn](../UniversalAlgebra/Horn.lean) | [Relations, definite clauses and denials](Horn.md) |
| [Universal](../UniversalAlgebra/Universal.lean) | [Disjunctive axioms and universal classes](Universal.md) |
| [ModelTheory](../UniversalAlgebra/ModelTheory.lean) | Ultraproducts of algebras |
| [Subdirect](../UniversalAlgebra/Subdirect.lean) | Irreducibility and subdirect decomposition |
| [Malcev](../UniversalAlgebra/Malcev.lean) | Term conditions and Jónsson’s lemma |
| [Admissibility](../UniversalAlgebra/Admissibility.lean) | Admissible rules and structural completeness |
| [Finite](../UniversalAlgebra/Finite.lean) | [Finite tables, search and data interchange](Finite.md) |
| [Structures](../UniversalAlgebra/Structures.lean) | Residuated lattices |
| [Extension](../UniversalAlgebra/Extension.lean) | [Completions, frames and canonical extensions](Extensions.md) |
| [Derive](../UniversalAlgebra/Derive.lean) | [Generating declarations](Declarations.md) |

The [Mathlib package](Mathlib.md) depends on the core library. The core can
be used independently. See [Contributing](Contributing.md) for build commands,
the compatibility modules and where to put new results.
