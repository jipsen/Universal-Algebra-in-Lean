# Library map

Start with `import Equational` to load the library. Each row below also
works as a selective import. For example, `import Equational.Variety`
loads the variety theorems and their dependencies. For just Birkhoff’s
theorem, use `import Equational.Variety.HSP`.

| Module after `Equational.` | Where to start |
|---|---|
| [Basic](../Equational/Basic.lean) | Signatures, algebras, subalgebras and the class–model correspondence |
| [Morphism](../Equational/Morphism.lean) | Homomorphisms, isomorphisms and categories |
| [Congruence](../Equational/Congruence.lean) | Quotients, congruence lattices and finite generation |
| [Free](../Equational/Free.lean) and [Logic](../Equational/Logic.lean) | [Derivations, free models and completeness](EquationalLogic.md) |
| [Order](../Equational/Order.lean) | [Shared foundations](Foundations.md) for complete orders, closure systems and polarities |
| [Variety](../Equational/Variety.lean) | [HSP, subvarieties and finite bases](Varieties.md) |
| [Quasivariety](../Equational/Quasivariety.lean) and [Relative](../Equational/Relative.lean) | [Quasi-equations and relative congruences](Quasivarieties.md) |
| [Horn](../Equational/Horn.lean) | [Relations, definite clauses and denials](Horn.md) |
| [Universal](../Equational/Universal.lean) | [Disjunctive axioms and universal classes](Universal.md) |
| [ModelTheory](../Equational/ModelTheory.lean) | Ultraproducts of algebras |
| [Subdirect](../Equational/Subdirect.lean) | Irreducibility and subdirect decomposition |
| [Malcev](../Equational/Malcev.lean) | Term conditions and Jónsson’s lemma |
| [Admissibility](../Equational/Admissibility.lean) | Admissible rules and structural completeness |
| [Finite](../Equational/Finite.lean) | [Finite tables, search and data interchange](Finite.md) |
| [Structures](../Equational/Structures.lean) | Residuated lattices |
| [Extension](../Equational/Extension.lean) | [Completions, frames and canonical extensions](Extensions.md) |
| [Derive](../Equational/Derive.lean) | [Generating declarations](Declarations.md) |

The [Mathlib package](Mathlib.md) depends on the core library. The core can
be used independently. See [Contributing](Contributing.md) for build commands,
the compatibility modules and where to put new results.
