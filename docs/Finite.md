# Finite computation

Run Python commands as modules from the repository root with Python 3.10+
so the search and conversion packages can share code. For example, to
convert a table and then check a search in Lean, run

```sh
lake build
python3 -m tools.conversion.ua tools/examples/example.mace4 Model.lean
lake env lean Model.lean
python3 -m tools.search.horn_search tools/examples/horn/graphs.json 5 --lean Replay.lean
lake env lean Replay.lean
```

The graph search produces 34 representatives. Replay checks the candidates
in Lean. Exhaustiveness of the Python search is a separate question.

| Task | Package or example |
|---|---|
| Inspect congruences and subvarieties | `lake env lean --run Examples/Finite/Demo.lean` |
| Search for separating quasi-equations | `python3 -m tools.search.quasi tools/examples/pointed.mace4 result --bound 2` |
| Test rules | [Admissibility](../tools/search/admissible.py) and [sample rules](../tools/examples/pointed-rules.json) |
| Cross-check order-four pomonoids | `python3 -m tools.enumeration.check_four` |
| Export Horn theories | [Export example](../Examples/Finite/HornExport.lean) and [replay instructions](Extensions.md) |
| Reproduce the residuated lattice tables | [Catalogue instructions](../README.md#residuated-lattices-through-order-five) |

The [published catalogue](../Catalogue) retains its existing URLs.
The [enumerator](../tools/enumeration/residuated.py) also generates
[ResiduatedCatalogue.lean](../Examples/Residuated/ResiduatedCatalogue.lean).
Regenerate that file when the tables change.

## Testing a specific homomorphism

In `UniversalAlgebra.Horn.Finite`, use `injectiveTest`, `surjectiveTest` and
`strongTest` to check injectivity, surjectivity and reflection of relations.
`embeddingTest` checks injectivity and reflection. `isomorphismTest` also
requires surjectivity. Use `embedTest` or `isoTest` to search over all
homomorphisms. The [graph tests](../Tests/Universal/Universal.lean) show
why a bijective homomorphism can fail the reflection test.
