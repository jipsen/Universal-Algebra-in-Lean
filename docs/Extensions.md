# Completions, representations, finite search and categories

Import `UniversalAlgebra` and open `UniversalAlgebra.Horn`. The examples in [Tests/Extension/Extensions.lean](../Tests/Extension/Extensions.lean) typecheck against the public entry point.

## MacNeille completion

[Cuts](../UniversalAlgebra/Extension/Cuts.lean) constructs the complete residuated lattice of fixed downsets of the MacNeille closure on a residuated pomonoid $P$. Its carrier is `MacNeille.Cut P`, its order is inclusion and its operations are supplied by `MacNeille.completion P`. For $C(S)=S^{ul}$ they are

$$A\wedge B=A\cap B,\qquad A\vee B=C(A\cup B),\qquad A\otimes B=C(A\cdot B),\qquad 1=C(↓e).$$

Both residuals are inherited. The order has arbitrary infima, hence arbitrary suprema. The embedding $x\mapsto ↓x$ preserves the unit, product, both residuals and every existing supremum and infimum, including empty ones when they exist. The proof that this is the MacNeille completion uses both density equations

$$A=\bigvee_{x\in A}↓x=\bigwedge_{A\subseteq ↓y}↓y.$$

For an existing residuated lattice the bundled map `MacNeille.embedding X` is a homomorphism in the original six-operation API. `MacNeille.injective` proves injectivity of the underlying map.

## Nuclei and conuclei

[Nucleus](../UniversalAlgebra/Extension/Nucleus.lean) works over arbitrary residuated pomonoids, with no commutativity assumption. For a nucleus $j$, the fixed points carry $j(xy)$ as product, $j(e)$ as unit and the original residuals. The key simplifications are $j(j(x)y)=j(xy)=j(xj(y))$. For a conucleus $k$ fixing the unit, the fixed points are closed under multiplication and the residuals are $k(x\backslash z)$ and $k(z/y)$. Both constructions produce a `ResiduatedPomonoid`. The generic constructor `CompleteRL.make` equips one with a residuated lattice structure when its order agrees with a supplied complete order.

## Polarities and residuated frames

[Polarity](../UniversalAlgebra/Order/Polarity.lean) starts with any incidence $R\subseteq X\times Y$. The derivations taking common attributes and common objects form an antitone Galois connection. Concepts are represented by closed extents. Their intents are recovered by `upper`. The concept lattice is complete. Object concepts are join-dense and attribute concepts meet-dense, with $\gamma(x)\le\mu(y)\iff xRy$.

A `ResFrame` combines an associative ordered ternary frame with a polarity. Incidence columns must be downsets and their left and right residual translations must again be represented by columns. The theorem `ResFrame.nuclear` derives the nucleus inequality from these translations. The resulting `ResFrame.algebra` is a complete residuated lattice, and `toConcept` and `ofConcept` are mutually inverse. Taking order as incidence recovers exactly the MacNeille nucleus (`orderClosure`).

## Canonical extensions

[Canonical](../UniversalAlgebra/Extension/Canonical.lean) treats bounded lattices without distributivity. It uses all filters and ideals, including the improper ones, with incidence given by nonempty intersection. The point associated to $a$ is the extent of filters containing $a$. Theorems `order`, `meet_eta`, `join_eta`, `top_eta` and `bot_eta` give a bounded lattice embedding.

* `Bounded.dense` writes every element both as a join of meets and as a meet of joins of embedded elements.
* `Bounded.compact` reduces an inequality between a meet and a join of embedded sets to one between finite subfamilies. The proof extracts finite support from inductively generated filters and ideals.
* `Bounded.sigma` and `Bounded.piExt` extend an arbitrary finitary operation using boxes with closed lower and open upper endpoints. They take the join of local meets and the meet of local joins respectively. `compare` proves $f^\sigma\le f^\pi$ using the intersection of two such boxes. `extends_op` proves agreement on the original lattice. No smoothness assumption is imposed.

This construction differs from MacNeille completion. A canonical extension requires compactness and two-stage density. It need not preserve existing infinite joins or meets.

## Bounded morphisms and relational duality

[Dual](../UniversalAlgebra/Extension/Dual.lean) uses monotone maps that pull back the unit downset exactly, preserve the ternary relation and lift any related triple when any one of its coordinates is specified in the source. These exact lifting conditions are sufficient in the ordered case. Inverse image preserves all six complex-algebra operations, reverses composition and determines the frame map uniquely.

For discrete orders, `Frame.Discrete.represent` recovers a bounded map from a powerset map preserving the top, complements, decomposition into singletons, unit, fusion and both residuals. `inverseImage` gives the other direction. This is a correspondence of morphisms between the specified powerset algebras. No converse for arbitrary ordered frames or representation theorem for all abstract residuated lattices as full powersets is assumed.

## Atomic HSP

[Atomic](../UniversalAlgebra/Extension/Atomic.lean) proves

$$\mathbb V(K)=\mathbb H\mathbb S\mathbb P(K)=\mathrm{Mod}_{at}(\mathrm{At}(K)).$$

Here $\mathbb H$ uses surjective relation-preserving homomorphisms, $\mathbb S$ uses induced substructures up to embedding and $\mathbb P$ permits the empty product. The laws are universally quantified single equations or single relation atoms on terms. Conditional implications and denials use the Horn closure theorems in [Horn.md](Horn.md).

For a proposed model $A$, form the term algebra on its carrier, initially with empty relations. Intersect all kernels of evaluations into members of $K$. Every fact missing from the quotient is separated by one such evaluation. Hence the quotient belongs to $\mathbb S\mathbb P(K)$. Coding the finitely many variables of each fact in one common context shows that evaluation into $A$ factors through the quotient and is onto. `atomic_fixed` gives the axiomatizability criterion. The carrier universe is chosen large enough for both symbol families.

## Finite model search

[Export](../UniversalAlgebra/Finite/HornExport.lean) serializes the actual clauses and denials. [HornExport](../Examples/Finite/HornExport.lean) supplies two examples. The alphabet lists must have no duplicate symbols. Function symbols precede relations. A bare integer denotes a variable and an array denotes a symbol index followed by arguments. Equality uses the string "=" and a null conclusion expresses a denial. Each output model lists one flattened table per symbol in lexicographic tuple order, with the last coordinate varying fastest.

[The search](../tools/search/horn_search.py) grounds the clauses, propagates forced values and rejects a partial table if a relabelling already has a strictly smaller decided prefix. An unknown earlier comparison stops the test. For a function, a permutation acts on inputs and outputs. For a predicate it acts only on inputs. The method stores all permutations and grounded rules, which limits practical sizes. Use `--labelled` to turn off symmetry breaking.

```sh
lake build
lake env lean Tests/Audit.lean
lake env lean --run Examples/Finite/HornExport.lean tools/examples/horn
python3 -m tools.search.horn_search tools/examples/horn/graphs.json 5 --lean Replay.lean
lake env lean Replay.lean
python3 -m tools.search.horn_search tools/examples/horn/pomonoids.json 3 --lean Replay.lean
lake env lean Replay.lean
python3 -m unittest discover -s tools
python3 -m tools.enumeration.check_four
```

| Input | Representatives | Search nodes | Check |
|---|---:|---:|---|
| Five-vertex simple graphs | 34 | 183 | Lean replay of every representative |
| Three-element ordered monoids | 37 | 122 | Lean replay and independent comparison of all 213 labelled models |
| Four-element ordered monoids | 549 | 1697 | Independent comparison of every canonical table |

[Pomonoids4.json](../Catalogue/Pomonoids4.json) stores the order-four results. Each entry consists of the unit, multiplication table and order relation. [The independent checker](../tools/enumeration/check_four.py) fixes the identity at 0, tests all $4^9$ unital multiplication tables for associativity, combines the associative ones with compatible orders from the 219 labelled partial orders and minimizes under permutations fixing 0.

The optimized Python enumeration is computational. Lean replay proves modelhood of each emitted table for the bundled positive-size examples, without proving completeness of the pruning implementation. Use the earlier `Finite.classified` and `Finite.unique_distinct` for the fully proved exhaustive algorithm. The replay reader is for generated arrays with the indicated sizes and uses defaults for missing entries.

## Mathlib categories

From `MathlibBridge`, run `lake update`, then the cache command in [Horn.md](Horn.md), `lake build` and `lake env lean Audit.lean`. Import `Categories` and open `UniversalAlgebra.Horn.Mathlib`.

[Categories](../MathlibBridge/Categories.lean) equips mixed objects with a Mathlib category and a faithful carrier functor. Embeddings are monic and surjections epic. Universal Horn models form a full subcategory. The functors translating structures and maps in both directions give `equivalence`. The semantic translation theorem restricts this to `modelEquivalence` for each theory, including theories with denials. The target bundles Mathlib first-order structures and their homomorphisms, allowing empty carriers.

Use `ofBounded X` to start with Mathlib instances of `Lattice X` and `BoundedOrder X`. Use `toComplete` to obtain a Mathlib complete lattice from a project complete order, including a canonical extension or MacNeille completion. These conversions are explicit to avoid competing instances.
