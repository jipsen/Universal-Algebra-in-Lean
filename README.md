# Equational classes for Lean 4 · 0.16.0 (development)

[![CI](https://github.com/jipsen/Universal-Algebra-in-Lean/actions/workflows/ci.yml/badge.svg)](https://github.com/jipsen/Universal-Algebra-in-Lean/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25729002.svg)](https://doi.org/10.5281/zenodo.25729002)

**Companion project:** [CAL-db: Categories, Algebras and Logics](https://github.com/jipsen/CAL-db) is a mathematical knowledge base of algebraic structures, related logics, and categories. This repository develops the complementary Lean 4 infrastructure for formalization; the two projects are maintained separately.

**License:** [Apache License 2.0](LICENSE).

Version 0.16.0 introduces [universal classes](Universal.md), including disjunctive axioms, the representation theorem, compactness, finite membership and a Mathlib translation. The DOI below the title identifies the published v0.15.0 release.

Version 0.15.0 unifies term syntax, fully invariant congruences and positive Horn clauses. It shares proofs about algebraic lattices and closure systems, standardizes ℍ, 𝕊, ℙ and 𝕍, and consolidates finite enumeration and declaration helpers. See the [migration guide](REFACTORING.md) for API changes.

Version 0.14.1 adds corrected continuous integration and citation metadata; the mathematical source is unchanged from version 0.14.0.

Version 0.14 develops [AM–AT and AX](Extensions.md), including complete residuated lattices of cuts, canonical extensions, bounded maps, atomic HSP, finite search and Mathlib categories.

Version 0.13 develops [AA–AL, mixed signatures and Horn theories](Horn.md), including a separate [Mathlib bridge](MathlibBridge/Bridge.lean).

Version 0.12 adds [residuated lattices through order five](#residuated-lattices-through-order-five).

Version 0.11 adds [relative Jónsson lemmas](#u-relative-jonsson-lemmas) and [admissibility](#w-admissibility-and-structural-completeness).

Version 0.10 adds [relative congruences, quasi-equational deduction and finite searches](#relative-universal-algebra).

Version 0.9 adds [faster searches](#k-finite-search), [operation tables](#n-table-interchange) and the [quasivariety theorem](#quasivarieties).
Declare the operations and identities of a class once. Lean produces an ordinary typeclass, a first-order equational presentation, and proofs that the two interpretations on each carrier are mutually inverse. The declaration also generates binary and indexed products, homomorphism classes, congruences, quotients and the category of algebras.

Version 0.3 adds [free algebras and equational consequence](#free-algebras-and-equational-consequence). For each class, Lean proves that an identity is derivable exactly when its two terms define the same free element, and exactly when it holds in every algebra. The package also includes presentations by generators and relations, compactness and an optional mathlib free–forgetful adjunction.

## How to cite

If you use this library in a paper, thesis, mathematical formalization, or software project, please cite the version of the software you used. The citation metadata is maintained in [CITATION.cff](CITATION.cff); GitHub's **Cite this repository** button offers formatted citations.

### Recommended citation (version 0.15.0)

> Jipsen, P. (2026). *Universal Algebra in Lean* (Version 0.15.0) [Computer software]. Zenodo. https://doi.org/10.5281/zenodo.25729002

**BibTeX**

```bibtex
@misc{Jipsen2026UniversalAlgebraLean,
  author       = {Jipsen, Peter},
  title        = {Universal Algebra in Lean},
  year         = {2026},
  version      = {0.15.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25729002},
  url          = {https://doi.org/10.5281/zenodo.25729002},
  note         = {Computer software, Lean 4.37.1}
}
```

The earlier [v0.14.1 release](https://github.com/jipsen/Universal-Algebra-in-Lean/releases/tag/v0.14.1) remains archived at [Zenodo](https://doi.org/10.5281/zenodo.25659660).

### Citing a development revision or individual formalization

For reproducibility, identify the Git commit (or release tag), the Lean version, and, where relevant, the Lean module and declaration name. For work based on the development branch rather than a release, replace the release URL in the citation with the commit permalink and record the date accessed. GitHub's `y` keyboard shortcut turns a file URL into a commit-specific permalink.

### Related mathematical database

If your work also uses the definitions, class relationships, or finite-algebra data from [CAL-db: Categories, Algebras and Logics](https://github.com/jipsen/CAL-db), cite CAL-db separately using its [citation guidance](https://github.com/jipsen/CAL-db#how-to-cite).

## Try it

Clone this repository and enter its root directory:

```sh
git clone https://github.com/jipsen/Universal-Algebra-in-Lean.git
cd Universal-Algebra-in-Lean
lake build
```

GitHub Actions [CI](.github/workflows/ci.yml) checks the core Lean library, examples, regression tests, Python/Lean interchange tests, and the separate Mathlib bridge on pushes and pull requests.

Run `lake build` in the extracted project directory. This builds the library and checks the examples and regression tests. The project pins Lean 4.37.1 and requires no additional packages. The optional mathlib adapters are outside the default build.

Save the following as `Try.lean` at the project root and run `lake env lean Try.lean`. The inherited symbol `Mul.mul` and the notation `*` both work with Lean alone.

```lean
import Equational

equational class Band (A : Type u) extends Mul A where
  assoc (x y z : A) : x * y * z = x * (y * z)
  idem (x : A) : x * x = x

#print_theory Band

example {A : Type u} {B : Type v} [Band A] [Band B] (x : A × B) :
    x * x = x := Band.idem x

example {I : Type v} {X : I → Type u} [∀ i, Band (X i)] :
    Band (∀ i, X i) := inferInstance

example {A : Type u} (a : Band A) :
    Band.ofModel (Band.toModel a) = a := Band.ofModel_toModel a

example {A : Type u} (m : Equational.Model Band.Law A) :
    Band.toModel (Band.ofModel m) = m := Band.toModel_ofModel m
```

The printed presentation uses `symbol/arity`. Brackets give the number of variables, including any unused binders.

```text
Band
mul/2
assoc  [3]  mul(mul(x0, x1), x2) = mul(x0, mul(x1, x2))
idem  [1]  mul(x0, x0) = x0
```

To inspect the actual Lean objects, try `#print Band.Law`, `#print Band.instPi` and `#print axioms Band.representation`.

## Commands

| Command | Result |
| --- | --- |
| `equational class C ...` | Declare a Lean class, derive its full algebra API and register both product instances. |
| `derive_equational C` | Do the same for an existing class lacking both products. |
| `derive_theory C` | Derive the same API while keeping existing binary and indexed product instances. |
| `#print_theory C` | Preview the equations and arities without adding declarations. |

Choose one derivation command per class. Check existing instances first. A class with product instances under unrelated names can acquire overlapping instances if you use `derive_equational`.

## Free algebras and equational consequence

Continue the `Band` example. Writing `x y : Band.Term X` allows substitution of arbitrary words. The first step below reassociates `((xx)y)y` to `(xx)(yy)`. Congruence then applies idempotence to both factors.

```lean
namespace FreeBandDemo
open Band.Term

variable {X : Type u} {A : Type v}

theorem shorten (x y : Band.Term X) :
    Band.Derives (mul (mul (mul x x) y) y) (mul x y) :=
  (Band.Derives.assoc (mul x x) y y).trans
    (Band.Derives.congr_mul (Band.Derives.idem x) (Band.Derives.idem y))

example (x y : Band.Term X) :
    Band.Free.ofTerm (mul (mul (mul x x) y) y) = Band.Free.ofTerm (mul x y) :=
  Band.Free.ofTerm_eq.mpr (shorten x y)

example (x y : Band.Term X) :
    Band.Entails (mul (mul (mul x x) y) y) (mul x y) :=
  Band.derives_iff_entails.mp (shorten x y)

example [Band A] (ρ : X → A) (x : X) :
    Band.Free.lift ρ (Band.Free.gen x) = ρ x := rfl

example [Band A] (ρ : X → A) (f : Band.Hom (Band.Free X) A)
    (h : ∀ x, f (Band.Free.gen x) = ρ x) :
    f = Band.Free.lift ρ := Band.Free.lift_unique ρ f h

end FreeBandDemo
```

For a new class `C`, all three views of an identity are equivalent.

| View | Lean statement | How to use it |
| --- | --- | --- |
| Proof from the axioms | `C.Derives p q` | Use a rule for each law, congruence for each positive-arity operation, reflexivity, symmetry and transitivity. |
| Equality in the free algebra | `C.Free.ofTerm p = C.Free.ofTerm q` | `C.Free.ofTerm_eq` converts between equality and derivability. |
| Truth in every algebra | `C.Entails p q` | `C.derives_iff_entails` and `C.Free.ofTerm_eq_iff_entails` connect the other two views to validity. |

`C.Term X` is raw syntax. `C.Term.var x` introduces a variable and `C.Term.mul p q` applies a binary symbol called `mul`. If the class itself has a symbol named `var`, use `Equational.TermOn.var` for variables. The generic representation stores the arguments of an n-ary symbol as a function from `Fin n`. The generated constructors let you supply those arguments one at a time.

`C.Free X` is the quotient of raw syntax by derivability. Its inferred class instance lets you write ordinary operations on free elements. For example, use `*` on `Band.Free X` and `Band.Term.mul` on raw terms. The quotient is a model because each axiom has finitely many variables. The proof lifts just that finite tuple of quotient elements to representatives, then applies the corresponding instance of the axiom.

### Working with the generated API

| Name | Use |
| --- | --- |
| `C.evalTerm ρ p`, `C.eval_mul` | Evaluate a term and expand an operation in a target class instance. |
| `C.Derives.idem p`, `C.Derives.congr_mul d e` | Instantiate the law `idem` or combine proofs under `mul`. Law and operation names come from the class, including inherited fields. |
| `C.sound d ρ`, `C.complete h` | Evaluate a derivation at a chosen assignment, or turn a universally valid equation into a derivation. |
| `C.Free.gen x`, `C.Free.ofTerm p`, `C.Free.ofTerm_mul` | Introduce a generator, take the class of a word, or distribute the projection through an operation. |
| `C.Free.lift ρ`, `lift_gen`, `lift_ofTerm`, `lift_unique`, `hom_ext` | Extend an assignment to the unique homomorphism. To compare two such maps, check the generators. |
| `C.Free.induction` | Prove a property by a generator case and one case per operation. Each step receives the operands followed by the induction hypotheses. A constant contributes a base case. |
| `C.Free.map f`, `C.Free.map_gen`, `C.Free.algebra X` | Rename generators by a function and form the bundled algebra. |
| `p.subst σ`, `d.subst σ`, `C.Free.ofTerm_subst σ p` | Substitute in a term or derivation. On the quotient this agrees with homomorphic extension. |

Any generator type is allowed. `C.Free Empty` is initial. It can be empty for a signature without constants. Distinct generators can coincide when the axioms imply `x = y`. With decidable equality on `X`, `C.Free.gen_injective` uses two distinct elements of a model to separate generators. See [Tests/Free.lean](Tests/Free.lean) for both extremes and a proof by induction that every closed term in a particular theory equals its unit.

### Soundness, completeness and finite support

The proof system `Equational.Derives T` includes all substitution instances of the defining identities. Induction on proofs gives soundness and admissibility of substitution. To prove completeness, evaluate the two terms in the free model, assigning each variable its own class. The resulting equality is precisely derivability by effectiveness of the quotient. Conversely, `Equational.free_counterexample` separates any nonderivable pair in that one model. These are proof principles. They supply no general decision procedure for equality or search algorithm for derivations.

In `C.Entails p q`, where the variables have type `X : Type u`, validity quantifies over all carriers `A : Type u`, all records `a : C A` and all `ρ : X → A`. Use `intro A a ρ` followed by `letI := a`. This universe contains the free model. Once the equation is proved, `C.sound (C.complete h) ρ` applies in any carrier universe. For signatures in `Type s` the generic `Equational.Entails` uses `Type (max s u)` and `Entails.inModel` gives the same transfer.

`Equational.Theory.closure T` collects all finite-context consequences in the original syntax. It is extensive, monotone and idempotent. `Derives.cut` lets a proof reuse derived identities. `Theory.closure_iff` identifies closure with semantic validity, and `Theory.closure_eq_iff` characterizes equality of closures by equality of model classes over a fixed signature. Even for an infinite theory, `Derives.finite_support` and `Entails.compact` give a finite list of original axioms sufficient for each consequence.

### Generators and relations

Use `C.Presented R` for a relation `R : C.Term X → C.Term X → Prop` on specific words. The quotient imposes the least congruence containing their images in `C.Free X`. The class instance is inferred. `C.Presented.rel` proves each defining equality. A valuation satisfying `C.Presented.Respects R ρ` has a unique extension via `C.Presented.lift R ρ h` and `C.Presented.lift_unique`. The generic `Equational.Presented.ofTerm_eq_iff` identifies equality in the quotient with truth under all valuations respecting `R`.

In [Examples/Presentation.lean](Examples/Presentation.lean), the relation is `x₀ + x₀ = x₁` in a commutative monoid. The assignment `xᵢ ↦ i + 1` respects it. It maps `x₁ + x₁` to 4 and `x₂` to 3, proving that the renamed equation fails. Universal identities permit arbitrary substitution. A relation on named generators only constrains the chosen assignment.

## Homomorphisms and congruences

The following code continues the `Band` example above. It checks both directions of the quotient universal property in ordinary class notation.

```lean
variable {A : Type u} {B : Type v} [Band A] [Band B]

def fstHom (A : Type u) (B : Type v) [Band A] [Band B] :
    Band.Hom (A × B) A :=
  Band.Hom.mk Prod.fst (map_mul := fun _ _ => rfl)

example (f : Band.Hom A B) (x y : A) :
    f (x * y) = f x * f y := f.map_mul x y

example (θ : Band.Con A) : Band (Band.Quotient θ) := inferInstance

example (θ : Band.Con A) (x y : A) :
    Band.mkQ θ x = Band.mkQ θ y ↔ θ.r x y := Band.mkQ_eq_mkQ θ

example (θ : Band.Con A) (f : Band.Hom A B)
    (h : ∀ ⦃x y⦄, θ.r x y → f x = f y) :
    (Band.lift θ f h).comp (Band.mkQ θ) = f :=
  Band.lift_comp_mkQ θ f h

example (θ : Band.Con A) (f : Band.Hom A B)
    (h : ∀ ⦃x y⦄, θ.r x y → f x = f y)
    (g : Band.Hom (Band.Quotient θ) B)
    (e : g.comp (Band.mkQ θ) = f) :
    g = Band.lift θ f h := Band.lift_unique θ f h g e
```

### Generated interface for a class `C`

| Declaration | Use |
| --- | --- |
| `C.Hom A B` | A bundled, callable homomorphism between class instances on `A` and `B`. |
| `C.Hom.mk f` | Supply one proof for each operation, including constants. For a binary symbol `mul`, the argument is `map_mul := fun x y => ...`. |
| `C.HomClass F A B` | Typeclass for an existing family `F` of callable maps with a `CoeFun` instance. Construct it with `C.HomClass.mk` and bundle a member with `C.HomClass.toHom`. |
| `C.Hom.map_mul`, `C.HomClass.map_mul` | Operation-specific preservation lemmas for the two interfaces. The suffix is the field name, including inherited fields. |
| `C.Hom.id A`, `g.comp f`, `C.Hom.ext` | Identity, composition in function order and pointwise extensionality. |
| `C.Con A`, `C.Con.mk` | A congruence, built from a `Setoid A` and proofs `compat_op` for positive-arity operations. Constant compatibility follows from reflexivity. |
| `C.Con.diag A`, `C.Con.total A`, `C.Con.generated R` | The equality relation, the total relation and the least congruence containing `R`. |
| `f.ker`, `θ.compatible_term` | The kernel of a homomorphism and compatibility with every term. |
| `C.Quotient θ`, `C.mkQ θ` | The quotient with its inferred class instance and the canonical projection. |
| `C.mkQ_surjective`, `C.mkQ_eq_mkQ`, `C.ker_mkQ` | Surjectivity, equality of classes and recovery of the given congruence. |
| `C.lift`, `C.lift_mkQ`, `C.lift_comp_mkQ`, `C.lift_unique` | Descent of a homomorphism, its computation rule, the commutative triangle and uniqueness. |

The constructor `C.Con.mk` orders its arguments as the first tuple, the second tuple and one proof per coordinate. For a binary symbol `mul` this gives `compat_mul x y x' y' hx hy` with `hx : θ.r x x'` and `hy : θ.r y y'`. The corresponding lemma `θ.compat_mul hx hy` infers the elements. See [BandQuotient](Examples/BandQuotient.lean) for the full construction and [Morphisms](Tests/Morphisms.lean) for a custom map family.

The generic API also applies to models given directly. `Equational.Congruence.generated_le_iff` expresses leastness. For any `f`, the homomorphism `f.factor` on its kernel quotient is injective. Given `onto : ∀ y, ∃ x, f x = y`, the first isomorphism theorem `f.firstIso onto` has forward map `f.factor`. The operations and forward map are computable. Selecting an inverse from mere surjectivity uses `Classical.choice`. Given an explicit inverse, `Equational.Iso.ofInverse` is constructive.

## Category of algebras

A `C.Alg` object packages a carrier and its model. Two algebra structures on one type can be used simultaneously. `C.of A` bundles the current class instance, and `C.category` provides morphisms, identities, composition and proofs of the category laws. The category fixes a carrier universe. The underlying homomorphism type also supports maps across different universes.

```lean
example {X Y Z : Band.Alg.{u}} (f : Band.category.Hom X Y)
    (g : Band.category.Hom Y Z) (x : X) :
    Band.category.comp g f x = g (f x) := rfl

example {X Y : Band.Alg.{u}} (f : Band.category.Hom X Y) (x y : X) :
    f (x * y) = f x * f y := (Band.Alg.toHom f).map_mul x y
```

`C.Alg.toHom` and `C.Alg.ofHom` move between categorical arrows and the class-facing presentation, preserving the underlying function by definition. `Equational.Algebra.prod`, `fst`, `snd`, `pair` and `pair_unique` implement binary products. `Equational.Algebra.pi`, `proj`, `lift` and `lift_unique` give the indexed universal property. An index universe larger than the carrier universe produces an object in the larger universe.

### Optional mathlib adapter

[Optional/MathlibCategory.lean](Optional/MathlibCategory.lean) registers `Category`, `ConcreteCategory`, `FunLike` and the faithful forgetful functor for all theories. [Optional/CategoryExamples.lean](Optional/CategoryExamples.lean) tests the usual `X ⟶ Y`, `𝟙 X` and `f ≫ g` notation on a freshly generated class and verifies the quotient triangle. In mathlib's diagrammatic order, `f ≫ g` means `g.comp f`. [Optional/FreeAdjunction.lean](Optional/FreeAdjunction.lean) builds the free functor for small signatures, its natural hom-set equivalence, the unit and counit, and the adjunction. With `CategoryTheory` open, `Equational.Free.adjunction Band.Law` has type `Equational.Free.functor.{u} Band.Law ⊣ forget Band.Alg.{u}`. These files were checked with mathlib 4.19.0. The default project remains independent of mathlib.


## What gets proved

For any supported class `C` and carrier `A`, the generated maps have types

```text
C.toModel : C A → Equational.Model C.Law A
C.ofModel : Equational.Model C.Law A → C A
```

Here `C.Sym n` is the inductive type of symbols of arity `n`. `C.Law m l r` is an inductive predicate with one constructor per axiom stating that terms `l` and `r` in `m` variables form a defining identity. It records the given axioms. Use `Equational.Theory.closure C.Law` to include all derived identities.

A model consists of `Ops C.Sym A` together with `Models C.Law A` for those operations. `C.toOps` builds the interpretation. The forward proof evaluates each displayed identity using the original law. The reverse proof specializes a semantic law to a tuple of class variables. Lean checks both composites.

| Generated name | Statement |
| --- | --- |
| `C.ofModel_toModel` | `C.ofModel (C.toModel c) = c` |
| `C.toModel_ofModel` | `C.toModel (C.ofModel m) = m` |
| `C.representation` | Both maps and proofs packaged in `Equational.Representation C C.Law` |
| `C.instProd`, `C.instPi` | Ordinary instances built by converting factors to models, taking their product and converting back |

The maps are explicit. This lets two different algebras share a carrier without forcing one global interpretation. Use `letI := C.ofModel M` to use the operations through typeclass inference in a local proof.

## Where the mathematics lives

- [Core](Equational/Core.lean) defines terms, semantics and homomorphisms. Induction on terms proves `map_eval`. Applying it to product projections gives `Model.prod` and `Model.pi` for every theory. The generic semantics permits arbitrary sets of equations.
- [Closure](Equational/Closure.lean) proves preservation by surjective homomorphisms and reflection by injective homomorphisms. `M.sub P hp` restricts to a closed predicate. `M.image ops h hh onto` equips given target operations with the transferred laws. These are the closure results for H, S and P. The converse is proved in [HSP](Equational/HSP.lean). The proof of completeness of equational logic is in `Consequence.lean`.
- [Hom](Equational/Hom.lean) and [Quotient](Equational/Quotient.lean) define maps, compatible relations, finite-arity quotient lifting and the universal property. [Isomorphism](Equational/Isomorphism.lean) proves the first isomorphism theorem.
- [Category](Equational/Category.lean) supplies the category of bundled models and product universal properties. [DeriveAlgebra](Equational/DeriveAlgebra.lean) specializes this infrastructure for every reflected class.
- [Deduction](Equational/Deduction.lean) defines terms on arbitrary generators and the proof system. [Theory](Equational/Theory.lean) develops cut and deductive closure.
- [Free](Equational/Free.lean) constructs the free model and proves unique extension. [Consequence](Equational/Consequence.lean) proves completeness, relates closed theories to model classes and proves functoriality. [Compactness](Equational/Compactness.lean) proves finite support.
- [Presentation](Equational/Presentation.lean) proves the universal property and local consequence theorem for generators and relations. [DeriveFree](Equational/DeriveFree.lean), [DeriveInduction](Equational/DeriveInduction.lean) and [DerivePresented](Equational/DerivePresented.lean) generate the class-specific operations and theorems.
- [Bridge](Equational/Bridge.lean) defines representations, model extensionality and the finite-tuple lemmas used by the reverse map.
- [Reflect](Equational/Reflect.lean) reads the elaborated Lean projections, including inherited fields. [Generate](Equational/Generate.lean) emits the theory, maps, proofs and instances. The elaborator produces Lean declarations subject to kernel checking.

## Worked examples

- [Bands](Examples/Bands.lean) takes the product of a left-zero and a right-zero band. The resulting multiplication reduces to `(a,b) * (c,d) = (a,d)` by `rfl`.
- [Free bands](Examples/FreeBands.lean) derives an identity, uses completeness to convert an ordinary algebraic proof to a derivation, and refutes commutativity in a two-element band.
- [Presented monoid](Examples/Presentation.lean) evaluates a homomorphism out of a quotient of the free commutative monoid on infinitely many generators.
- [Ordered groups](Examples/OrderedGroups.lean) combines two parents in a lattice-ordered group with five operation symbols. Only the final class needs the derivation command.
- [Transfers](Examples/Transfers.lean) obtains the additive commutative monoids of multiples of `d` and residues modulo `k+1` from the natural numbers.
- [Residues](Examples/Residues.lean) constructs the quotient by the kernel of modular reduction. It evaluates the sum of the classes of 17 and 24 modulo 5 and checks that the resulting remainder is 1.
- [Products](Tests/Products.lean) checks different universes, the empty index, nested products, zero to three arguments, implicit law variables and signatures with no symbols or no laws. [Rejections](Tests/Rejections.lean) checks diagnostics.
- [Optional mathlib example](Optional/WithMathlib.lean) uses `Semigroup`, `One` and `Inv`. It also checks by `rfl` that the transported semigroup product agrees with mathlib's. This separate example was tested with mathlib 4.19.0.

## Use from another Lake project

For a project using `lakefile.toml`, extract this package beside it. Add the following dependency, adjusting the relative path if needed.

```toml
[[require]]
name = "equational"
path = "../EquationalClasses"
```

Build with `lake build Equational` and use `import Equational`. In a mathlib project, run `lake env lean ../EquationalClasses/Optional/WithMathlib.lean` after building. An independent project should select a toolchain compatible with its mathlib release.

To use the optional mathlib adapter, copy `MathlibCategory.lean`, `FreeAdjunction.lean` and `CategoryExamples.lean` from the package's `Optional/` directory to an `Optional/` directory in your mathlib project. Add `[[lean_lib]]` with `name = "Optional"` to that project's Lake configuration if needed. Run `lake build Optional.FreeAdjunction` and `lake env lean Optional/CategoryExamples.lean`. Import `Equational` and `Optional.FreeAdjunction` where needed.

To inspect the axiom dependencies of representative proofs, run `lake env lean Optional/Audit.lean` in the core project after `lake build`. The checks for completeness, compactness, the unique extension theorems and the generated induction principle use only `propext` and `Quot.sound`.

## Scope

The generator handles finite presentations with one universe-polymorphic carrier `(A : Type u)`. Operations are curried, homogeneous and finitary. Laws quantify over elements and equate terms made from those elements and the operations. Constants and equations with no variables are allowed. The empty product works with the vacuous family of class instances, as shown in the tests. Empty carriers are permitted where the signature allows them.

The generator flattens inherited fields into each class's own signature. It does not yet generate signature morphisms for parent inclusions. Extra scalar parameters, auxiliary fields such as `Nat → A → A`, predicates, conditional equations and arbitrary higher-order data are outside this fragment. For example, mathlib's `Monoid` contains an auxiliary power operation. For now use a pure equational presentation of the monoid laws. Different product types can live in different universes.

This package supersedes the two earlier prototypes. Importing those prototypes alongside it would duplicate names and syntax.

## Birkhoff's HSP theorem

Import `Equational.HSP` or `Equational` and open `Equational.Birkhoff`.
Run `lake build` with Lean 4.37.1. No mathlib dependency is needed.

For a signature S in Type u, Alg S bundles a carrier in Type u with operations
via Algebra (Free.noLaws S). A class is a predicate on these bundles.
ℍ uses onto homomorphisms, 𝕊 uses injective homomorphisms, and ℙ uses
dependent products indexed in Type u, including the empty product. 𝕊
therefore includes isomorphic copies. Empty carriers are allowed when the
signature permits them.

* TermOn.finiteContext jointly codes two terms using finitely many variables.
* kernel_iff identifies derivability from Id K with equality under all K-valuations.
* sub_product_iff characterizes embeddability in a product by separation of pairs.
* free_in_SP embeds the relatively free algebra by choosing separating maps.
* representation maps that algebra onto a given model by evaluation at the identity.
* hsp gives 𝕍 K = Mod (Id K). variety_iff characterizes equational classes.
* least, monotone, idempotent, same_identities, generated_eq_iff and
  identities_closed describe the two closure operators.
* single_generator specializes to powers of one algebra. finiteFree_generates
  proves that free models on finite sets generate Mod T.

The choice of separating maps uses classical choice. There is no enumeration
of the entire class K. The product needs at most one coordinate per ordered
pair of distinct elements in the relatively free algebra.

## Version 0.4 · Varieties, theories and fully invariant congruences

Import `Equational` and open the following namespaces as needed.

```lean
open Equational Equational.Birkhoff Equational.CompleteOrder
variable {S : Nat → Type} (K : ClassOf S) (V W : Variety S)
example : 𝕍 K = ℍ (𝕊 (ℙ K)) := rfl
example : V ≤ W ↔ W.fcon ≤ V.fcon := Variety.fcon_dual
example : (V ⊔ W).fcon.variety = V ⊔ W := Variety.fcon_roundtrip _
```

The blackboard-bold names are ordinary namespaced Lean identifiers.
For the identity operator use `Birkhoff.Id` to avoid Lean's built-in Id.
The three constituent operators act on predicates on bundled algebras.
In particular ℙ takes literal products, and 𝕊 includes isomorphic copies. The composite 𝕍
is a closure operator under literal class inclusion.

* [CompleteOrder](Equational/CompleteOrder.lean) defines a dependency-free
  CompleteOrder with arbitrary infima and derived suprema. Use iInf and
  iSup for indexed families, including empty families. Open the
  Equational.CompleteOrder scope for ⊓, ⊔, ⊤ and ⊥. These are local
  library definitions, independent of mathlib's CompleteLattice.
* [FullyInvariant](Equational/FullyInvariant.lean) uses the existing
  Congruence on the absolutely free algebra of terms over Nat. Invariance
  under simultaneous substitution is equivalent to preservation by all
  endomorphisms. The theory of θ tests each finite-context law under
  all tuples of terms. Finite support proves recovery of θ. Extending a
  tuple with the instantiated left side handles the converse even at arity zero.
* [Duality](Equational/Duality.lean) bundles the two order-reversing
  equivalences as theoryDuality and congruenceDuality. Use map_sup,
  map_inf and symm for either direction. EqTheory.fcon preserves both
  operations. All three inclusions are ordinary inclusion, with no
  implicit order reversal in their definitions.
* [Tests](Tests/Lattices.lean) checks the notation, the two empty families,
  the nullary case and the fact that identifying two different generators
  forces the total fully invariant congruence.

For a family of varieties the meet is intersection and the join is
𝕍 applied to the union. The least variety consists of all algebras
with at most one element, subject to the signature. For closed theories
and fully invariant congruences take intersections for meets and generate
from the union for joins. The least fully invariant congruence is equality.

## Version 0.5 · Subvarieties and finite bases

Run `lake build` and `lake env lean Optional/Audit.lean` under Lean 4.37.1.
The default project uses Lean alone. Import `Equational` and open
`Equational` and `Equational.CompleteOrder`. See [Tests/Relative.lean](Tests/Relative.lean)
for examples with explicit universe parameters.

### Quotient correspondence

[InvariantQuotient](Equational/InvariantQuotient.lean) introduces InvCon on
an arbitrary model, using invariance under actual endomorphisms. For a
fully invariant θ, pulling back along the quotient embeds InvCon(A/θ)
in the interval above θ. Full invariance of θ makes endomorphisms of A
descend. The converse lifting property is a separate issue.

* InvCon.image_iff characterizes the image for arbitrary A. The relation
  induced on the quotient must respect all quotient endomorphisms.
* InvCon.correspondence, pull_order, push_pull and pull_push identify the
  entire interval with InvCon(A/θ) when every quotient endomorphism lifts.
* InvCon.term_lifts and free_lifts prove this condition for term algebras
  and relatively free algebras on any generator type. Choose preimages of
  the generator images and extend by freeness.

### Relative duality

[Subvariety](Equational/Subvariety.lean) takes any V and forms the complete
lattice of W ≤ V. Its top is V, including for the meet of an empty family.
V.relativeCon is InvCon on Free.model V.theory.laws Nat.
Subvariety.duality V exchanges all joins with meets. The forward map W.con
relates [p] and [q] exactly when W validates p = q (con_ofTerm and
Variety.related_iff). Its inverse Subvariety.ofCon pulls back to the term
algebra and uses the earlier absolute duality. The order is inclusion on
both sides.

### Finite bases

[Algebraicity](Equational/Algebraicity.lean) defines Compact by the finite
subjoin criterion. A selected list suffices if every upper bound of the
selected terms dominates the element. CoCompact reverses the inequalities.
Compact.{u,v} tests families in Type v for a lattice in Type u.
Finite bases imply compactness at every index universe. For the converse
the family of finite fragments needs only the signature universe. The
equivalences allow any larger index universe as well.

EqTheory.finite_witness extracts finitely many contributing theories for
one law using Theory.closure_finite. Combining the lists proves compactness
of every finitely generated fragment. Every theory is the join of its
fragments. Compactness reduces that join to finitely many lists, whose
concatenation is a finite basis. OrderDuality.coCompact_iff transfers the
result to varieties.

[RelativeBasis](Equational/RelativeBasis.lean) proves the corresponding
results inside V. A fragment is V intersected with the models of a finite
list of laws valid in W. Subvariety.restrict_coCompact adds V as one
extra meet factor, including when the family was empty. Every W is the
meet of its relatively finitely based fragments. Thus W is dually compact
inside V exactly when finitely many additional identities define it there.
No compactness of V is assumed. Via duality this gives Subvariety.con_algebraic
and Subvariety.con_compact_iff for the relatively free algebra.

## Version 0.6 · Congruence generation and subdirect representation

Import `Equational`. Open `Equational`, `Equational.CompleteOrder` and
`Equational.Birkhoff` as needed. Build with Lean 4.37.1 using `lake build`.
Run `lake env lean Optional/Audit.lean` to inspect the proof dependencies.

### A. Complete sublattice

[CongruenceLattice](Equational/CongruenceLattice.lean) gives the ordinary
congruences their inclusion order and arbitrary meets. For any family of
fully invariant congruences, `InvCon.forget_inf` and `InvCon.forget_sup`
identify their underlying meets and joins with those in Con A. Pullback
of the ordinary join under each endomorphism is an upper bound for all
the original congruences. The join is thus fully invariant. This also works
for empty families. `InvCon.orbit` computes fully invariant generation by
first closing the generating pairs under all endomorphisms and then taking
ordinary congruence generation.

### B and D. Compactness and finite generation

[FiniteGeneration](Equational/FiniteGeneration.lean) shares the argument
for Con A and InvCon A. The relation supported by finite lists of indices is
a congruence because each operation has finite arity. It contains each
factor and thus contains their join. This proves compactness of each
principal congruence. Every congruence is the join of the pieces generated
by individual related pairs, so compactness gives finite generation.
Use `Congruence.compact_iff`, `InvCon.compact_iff`, and the corresponding
`algebraic` and `principal_compact` results. The finite list in InvCon is
interpreted using fully invariant generation. Its endomorphism orbit may
be infinite. [RelativePairs](Equational/RelativePairs.lean) proves
`Subvariety.finiteBasis_iff_pairs` for arbitrary base varieties.

[Malcev](Equational/Malcev.lean) proves `Congruence.malcev` for any binary
relation R. Unary polynomials are built from the variable, parameters from
the carrier, and the basic operations. The finite zigzag of polynomial
images of R is compatible by changing one argument at a time.

### C. Birkhoff's subdirect representation theorem

[Maximal](Equational/Maximal.lean) proves a maximal-element principle by
iterating a progressive map and closing under suprema of chains.
[Irreducible](Equational/Irreducible.lean) extends a congruence maximally
while avoiding a compact principal congruence. Such a maximal separator is
completely meet-irreducible (CMI). Use `Congruence.meet_cmi` for the meet
decomposition and `Congruence.quotient_si_iff` for the quotient criterion.
`si_iff_monolith` identifies SI with existence of a least nonzero congruence.

[Subdirect](Equational/Subdirect.lean) defines a subdirect embedding by
injectivity and surjectivity onto each coordinate. For a bundled algebra X,
`X.diagonalSI` sends x to its classes modulo all CMI congruences.
`X.subdirect_representation` certifies this map, and `X.factor_si` certifies
the factors. `Algebra.si_iff_coordinate` proves the product characterization.
For a variety V, `sd_variety V` gives 𝕊𝔻 (siPart V.members) = V.members.
`generated_by_si` and `identities_si` give the generated variety and
equational theory consequences. Here 𝕊𝔻 means all algebras admitting a
subdirect embedding into a product of the indicated class.

SI excludes subsingletons. Empty products are permitted. The canonical
family for a singleton or empty carrier has no indices. The empty algebra,
when it exists, embeds in the one-element empty product. See
[regression tests](Tests/Subdirect.lean) for these cases and the two-element
algebra of empty signature.

## Version 0.7 · Term conditions and Jónsson's lemma

Use Lean 4.37.1. Run `lake build` for all default targets and
`lake env lean Optional/Audit.lean` to check the axiom dependencies.
The library continues to require no external packages. Start with

```lean
import Equational
open Equational Equational.Conditions Equational.Birkhoff
universe u
variable {S : Nat → Type u} (T : Theory S) (K : ClassOf S)
example : CD T ↔ Jonsson T := jonsson_iff
example : CP T ↔ Malcev T := malcev_iff
example (k : Nat) : NPerm T (k+2) ↔ HMChain T k := hagemann_mitschke k
example : CM T ↔ Day T := day_iff
example (h : ClassCD (𝕍 K)) : siPart (𝕍 K) = siPart (ℍ (𝕊 (ℙᵤ K))) := si_hsu h
```

Use V.theory.laws as T for any bundled variety V. CD, CP, NPerm and CM
quantify over models of the theory in the signature universe. The identities
use the existing TermOn syntax with Three and Four as variable types.
For distributivity and modularity the definitions state the nonautomatic
inequality in the meet-over-join law. The other inequality holds in every
lattice (with γ ≤ α in the modular case).

### E. Congruence distributivity

[TermConditions](Equational/TermConditions.lean) constructs congruences on
the free model by testing equality under variable identifications.
Congruence.along transports predicates across a join. The inductive Terms
predicate records a finite sequence as pairs of even and odd steps. Repeating
a term pads a sequence of odd length. For Jónsson terms the endpoints are
x and z, t(x,y,x) = x throughout, and consecutive terms agree on (x,x,z)
at even steps and (x,z,z) at odd steps. The proof of sufficiency transports
the middle argument along the join. Conditions.majority_cd supplies the
two-step special case.

### F. Permutability

[Permutability](Equational/Permutability.lean) proves the Mal'cev criterion
and identifies CP with NPerm T 2. NPerm T n reverses the starting colour
of an n-edge alternating congruence path, keeping its endpoints. HMChain T k
uses k+1 ternary terms indexed from 0 to k for n = k+2. Its laws are

* p₀(x,z,z) = x,
* pᵢ(x,x,z) = pᵢ₊₁(x,z,z) for i < k,
* pₖ(x,x,z) = z.

Necessity uses the free algebra on natural numbers. Collapse the generators
strictly below, at, and strictly above a position to x,y,z respectively.
Sufficiency evaluates consecutive terms on sliding triples along a path.
The intermediate HM predicate includes two endpoint equations. The public
hagemann_mitschke theorem uses exactly the conventional n−1 positions.

### G. Congruence modularity

[Day](Equational/Day.lean) proves the converse of day_of_cm. Day terms run
from x to w, take (x,y,y,x) to x, and agree alternately on (x,x,z,z)
and (x,y,y,w). Set δ = (α ∧ β) ∨ γ, where γ ≤ α. Starting at R₀ = β,
iterate Rₙ₊₁ = Rₙ ∘ δ ∘ Rₙ. The day_shift lemma proves that α ∩ Rₙ ⊆ δ
persists under this iteration. Every β ∨ γ path belongs to some Rₙ.
The module also proves that CD implies CM.

### H. Ultraproducts and Jónsson's lemma

[Ultraproduct](Equational/Ultraproduct.lean) extends proper filters using
the project's maximal-element theorem. Ultra.agreement relates tuples
agreeing on a large set. Ultra.product is the quotient of the ordinary
dependent product by this congruence. ℙᵤ K consists of these ultraproducts.

[JonssonLemma](Equational/JonssonLemma.lean) starts with a subalgebra C
of a product mapping onto an SI algebra. The kernel θ is completely
meet-irreducible and CD makes it meet-prime. For each coordinate set J let
η(J) denote agreement on J inside C. The sets J with η(J) not below θ
form a proper ideal. Extend its dual filter and use the resulting
ultrafilter to factor the surjection through the image of C in the
ultraproduct. The input to jonsson_lemma is ClassCD (𝕍 K). Alternatively
jonsson_of_terms takes Jonsson (Birkhoff.Id K).

[FiniteJonsson](Equational/FiniteJonsson.lean) gives the exact SI class
equalities si_hsu and si_hs. FiniteGenerators requires a finite covering
list of algebras and a finite covering list for each carrier. No decidable
equality is required. Under the project's empty-carrier convention the
quotient of the full product may be empty even when an ultrafilter
concentrates on nonempty factors. The finite argument proves the embedding
needed for ℍ𝕊, which remains valid in this case.

[Tests/TermConditions](Tests/TermConditions.lean) works out the two-element
algebra with ternary majority and parity. It tests the generated variety
via its identities, both the two- and three-edge permutability criteria,
Day terms and the finite SI equality.

## Version 0.8 · Finite searches and the subvariety lattice

Run these commands in the extracted project with Lean 4.37.1.

```sh
lake build
lake env lean --run Demo.lean
lake env lean Optional/Audit.lean
```

[FiniteSI](Examples/FiniteSI.lean) is a working template. Import
`Equational` and open `Equational`, `Equational.Search` and
`Equational.Birkhoff`. Supply a signature S, a covering list of its
dependent pairs of arities and symbols via `symbols`, and one Table per
generator. Each Table bundles an Alg, a covering list of its carrier
and decidable equality. The certificate used by `certified check L cd`
is a proof of `ClassCD (𝕍 (family L))`. In the example a common majority
term provides it. Without that hypothesis one may still use the finite
searches, but a list of SI subquotients alone need not be complete for
the generated variety.

### I. Executable enumeration

* [Enumeration](Equational/Enumeration.lean) defines Enum, a list with
  coverage proof. Its function enumeration works with empty types.
* [FiniteSearch](Equational/FiniteSearch.lean) enumerates all closed
  subsets, compatible kernels of labellings, homomorphisms and isomorphisms.
  The SI test asks for a distinct pair in every nonzero congruence.
  A block code f represents the kernel f(x) = f(y). Choosing a representative
  of each class proves exhaustiveness. The computation searches functions
  directly and does not call a choice oracle.
* [HSOrder](Equational/HSOrder.lean) proves transitivity using a pullback,
  and proves that mutual HS implies isomorphism for finite algebras.
  [Subquotients](Equational/Subquotients.lean) proves that every HS image
  is isomorphic to an enumerated quotient of a closed subset. The executable
  comparison tests for an onto homomorphism from a closed subset.
* For D : Table S and c : Checks S, use D.subalgebras c, D.partitions c,
  D.quotients c, (D.isos E c).items, D.isSI c, D.leHS E c. The relation
  matrices in partitions are deduplicated by equality. Quotients are
  deduplicated up to isomorphism. Low-level Enum lists guarantee coverage,
  and different labellings can represent the same congruence. Use a
  duplicate-free input list when counting maps or subsets.
* The canonical search in version 0.9 reduces the number of candidate kernels to the Bell number. Subset and function searches can still grow exponentially or faster.

### J. Downsets

[SICatalogue](Equational/SICatalogue.lean) proves that the computed SI list
contains exactly one representative per isomorphism class, using finite
Jónsson for completeness. The point set is Fin C.reps.length, with point
i below j when algebra i is a homomorphic image of a subalgebra of j.
The abstract result also covers infinite signatures by classical decision
of the symbol checks in the existence proof.

[Downsets](Equational/Downsets.lean) proves subvariety_downsets. For
a catalogue C, C.encode W selects the SI members of W. C.decode D
generates the variety of the selected representatives. SI generation
proves order reflection. Applying finite Jónsson to the smaller generating
family D proves that encoding after decoding gives exactly D. The empty
downset therefore corresponds to the trivial variety. Theorems mem_inf
and mem_sup identify arbitrary meets and joins with intersection and union.

[Compute](Equational/Compute.lean) connects these maps with the executable
matrix and downset masks. The matrix is indexed by row below column.
C.certified_masks asserts that each reported mask describes exactly one
subvariety, C.all_represented covers every subvariety, C.mask_unique proves
uniqueness in the other direction, and C.masks_nodup proves no repetitions.
Theorem finite_distributive combines the finiteness and distributivity
conclusions. The numerical examples are checked by Lean evaluation with
expected-output regression tests. The abstract correctness proofs use
the kernel, without native_decide.

### Worked examples

The ternary operation m(x,y,z) returns y when y = z and x otherwise.
The unary operation is identity on the first generator of size 3, and
interchanges the two points on the second generator. The first generator
alone gives a chain of three subvarieties. Taking both gives the SI points
in order (two-element identity, three-element identity, two-element swap).
Only the first is strictly below the second. The six masks are 000, 001,
100, 101, 110 and 111. The resulting lattice is the product of chains
of sizes 3 and 2. The tests in [Finite](Tests/Finite.lean) also cover empty
carriers, a constant symbol, SI tests and the five partitions of a
three-element carrier of empty signature.

### K. Finite search

Lean now builds partitions by inserting a point into a new block or into one
existing block. In [FiniteSearch](Equational/FiniteSearch.lean),
`Partition.complete` and `Table.canonical_cover` prove coverage by induction.
`Table.blocks` remains available for all label maps. Congruence enumeration,
SI tests, partitions, quotients and the SI catalogue now use canonical
representatives. The isomorphism decision in `Table.sameTest` searches
for a single bijective homomorphism. The proof supplies the inverse.

The optional Python 3.10+ [backend](tools/finite.py) uses only the standard
library. These algorithms are independent computations outside the Lean kernel.
From the project root, after `lake build`, try

```sh
python3 tools/test_ua.py -v
python3 tools/ua.py tools/majority.mace4 --analyse result
dot -Tsvg result/downsets.dot -o result/downsets.svg
```

Only rendering requires Graphviz. [HS order](tools/majority/hs.svg) and
[downsets](tools/majority/downsets.svg) are included for the two generators
of Examples.FiniteSI. The Python order is by size, with A0 the two-element
identity, A1 the two-element swap and A2 the three-element identity.
A0 lies below A2. The six downsets describe subvarieties here because the
common majority term gives congruence distributivity. For arbitrary input the
program computes SI members of ℍ𝕊 and their downsets. Identifying these with
the SI members and subvarieties of 𝕍 requires additional hypotheses.

* `a.closure(seeds)` schedules tuples when their last required element arrives.
  Nullary operations contribute seeds. `a.subsets()` enumerates nonempty closed sets.
* `a.cg(pairs)` uses union-find and repeatedly groups rows by input blocks,
  merging outputs until stable. `a.congruences()` uses NextClosure on pairs.
  A kernel tuple labels each element by the least member of its block.
* `onto(a,b,iso=True)` refines colours jointly using operation positions,
  then backtracks with homomorphism propagation. Omitting the flag permits
  proper surjections. A successful return is the image tuple.
* `catalogue` factors closed subsets, checks SI via principal congruences,
  and merges isomorphic results. `covers` removes transitive edges.
  `downsets` enumerates maximal-element antichains, including the empty one.
  Deleting one maximal element gives a lower cover. The CLI materializes
  the full list, so large antichains can exhaust memory.

### N. Table interchange

Use a fresh destination path for each command.

```sh
python3 tools/ua.py tools/example.mace4 Model.lean
lake env lean Model.lean
python3 tools/ua.py tools/example.mace4 model.ua
python3 tools/ua.py model.ua models.sqlite
python3 tools/ua.py models.sqlite out.portable
python3 tools/ua.py out.portable out.prover9
```

The CLI handles positive sizes, elements numbered from zero, total operations
and lexicographic tables with the last argument fastest. Symbols are sorted
by name and arity. Metadata such as model numbers and element names is omitted.

* .mace4, .standard, .prover9 and .out use LADR standard interpretation
  blocks with unquoted symbols. .portable uses the nested JSON-compatible
  [interpformat](https://www.cs.unm.edu/~mccune/prover9/manual/2009-02A/m4-interpformat.html)
  representation. Relations, partial functions and theorem-prover scripts
  are outside this format.
* .ua handles a single UACalc basicAlgebra XML document with intArray rows.
  Composite algebra recipes are unsupported.
* .json stores a list of objects with size and operations. Each operation has
  symbol, arity and a flat values array. .db or .sqlite uses this project's
  algebras(id, size, data) schema with one JSON object per data cell.
* .lean generates a common signature, symbol enumeration, tables and
  entry checks. To export from Lean, append the following to Model.lean
  and run `lake env lean --run Model.lean`. This writes the specified path.
  For existing Lean tables supply all symbols in the names list.
  Carrier numbers follow the order of `D.el.unique.items`.

```lean
def main : IO Unit :=
  Equational.Search.Table.writeJSON "export.json" Imported.tables Imported.names
```

### Quasivarieties

[Quasi](Equational/Quasi.lean) defines a clause as a finite context,
a list of equations and a single equational conclusion. It expresses

$$
\forall \vec x\;\left(\bigwedge_{i<r}s_i=t_i\;\Longrightarrow\;s=t\right).
$$

`Quasi.equations_models` recovers ordinary theories with empty premises.
`Quasi.generated` proves

$$
\operatorname{Mod}(\operatorname{Laws}(K)) =
\mathbb Q(K) = \mathbb S\mathbb P\mathbb P_u(K)
\subseteq \mathbb V(K).
$$

The inclusion is `quasi_le_variety`. Products include the empty product.
For preservation, intersect the finitely many premise sets in the
ultrafilter, apply the clause coordinatewise and use separation.
For the converse, fix distinct elements x and y. Every finite list of
operation rows has a realization in a member of K separating them.
Otherwise that list implies x = y in K, giving a clause false in the
original algebra. Extend the filter of cones of finite lists to an
ultrafilter. The local assignments now define a homomorphism separating
x and y in the ultraproduct. Taking all pairs finishes the proof.
`Quasi.fixed` characterizes axiomatizable classes by the fixed points of ℚ.

[Fast](Equational/Fast.lean) gives `D.clauseTest c` and
`D.quasiTest alphabet generators`. For a finite algebra and finite signature
the whole operation diagram is finite, so `Table.quasi_iff` proves that
membership in ℚ(K) is equivalent to separation by K itself. K may be
infinite in this theorem. The executable decision uses a finite list.

[Tests.Quasi](Tests/Quasi.lean) checks the clause c = d implies x = y.
It holds on three elements with distinct constants. Identifying the
constants while retaining the third element gives a two-element
homomorphic image violating it. Quasi-identities are supplied as Lean data.
The separate quasi_class command below packages these clauses over an existing signature.

## Relative universal algebra

All new definitions are in `Equational.Quasi`. Run `lake build` first.
The [worked Lean tests](Tests/QuasiDevelopment.lean) include a complete
classification of sets with two constants. The proof uses arbitrary carriers.

### O. Relative congruences

Let $K=\operatorname{Mod}(T)$. For an algebra $A$, write

$$
\operatorname{Con}_K A=\{\theta\in\operatorname{Con} A : A/\theta\in K\}.
$$

[RelCon](Equational/RelCon.lean) defines `Rel T A` by closure under the
clauses of T. Theorem `quotient_iff` proves the displayed characterization.
Intersections give meets. Joins close the union under equivalence,
operations and all Horn rules. The least element is equality when A belongs
to K. For general A it is the least relation whose quotient belongs to K.
`Rel.gen_le` supplies the universal property of generation.
`Rel.algebraic` and `Rel.compact_iff` identify the compact elements as
those generated by finite lists of pairs.

### P. Relative subdirect representation

[RelativeSI](Equational/RelativeSI.lean) separates each omitted pair by
a completely meet-irreducible relative congruence. Maximal avoidance uses
compactness of principal relative congruences. The corresponding factors
are relatively subdirectly irreducible (RSI). Theorems `representation`
and `coordinate` give

$$
K=\mathbb{SD}(K_{\mathrm{RSI}}).
$$

For a member of K, relative subdirect irreducibility is equivalent to
every subdirect representation by members of K having an injective
coordinate. Subsingleton algebras use the empty product and are excluded
from the RSI class.

### Q. Subquasivarieties

[QuasiTheory](Equational/QuasiTheory.lean) constructs complete orders on
`SubQ T` and `Extension T`. The map `dual T` is an order-reversing
bijection between subquasivarieties of K and consequence-closed
quasi-equational theories containing T. It sends a class to its valid
clauses. Its inverse takes models. Meets of classes are intersections
bounded by K, including for the empty family. Joins are generated by
the union. [QuasiCompact](Equational/QuasiCompact.lean) proves that the
theory lattice is algebraic and the subquasivariety lattice dually algebraic.

### R. Deduction and declarations

The rule `Proof.given` inserts a hypothesis. Other constructors express
reflexivity, symmetry, transitivity, operation compatibility and applications
of clauses under arbitrary valuations. On the term algebra, `Derivable T c`
takes the premises of c as hypotheses. The proof of `completeness` uses
the quotient by the derived congruence as a canonical model.
`compactness` extracts a finite list of axioms sufficient for each consequence.

Use [QuasiDeclare](Equational/QuasiDeclare.lean) over an existing signature.
The following example is self-contained.

```lean
import Equational
open Equational Equational.Quasi

inductive Symbols : Nat → Type
  | c : Symbols 0
  | d : Symbols 0

quasi_class PointRule over Symbols with_laws
  [quasi_id 2 assuming [(.app .c Fin.elim0, .app .d Fin.elim0)]
    conclude (.var 0, .var 1)]

#check PointRule.theory
#check PointRule.relative
#check PointRule.subclasses
#check PointRule.check
#check PointRule.complete
#check PointRule.axiomatized
```

This command generates a class predicate on algebras, its finite clause
list, theory, relative congruence and subclass types, executable finite
model checker, completeness theorem and fixed point theorem. Use the
existing signature machinery for operations. The macro takes Lean terms
for the two sides of each equation.

### S. Finite computations

[QuasiSearch](Equational/QuasiSearch.lean) provides `relatives ops L D`,
a covering enumeration of relative congruences of D for $\mathbb Q(L)$.
It checks the canonical quotient tables by finite separation.

`masks ops L` computes the distinct traces of subquasivarieties on a
given list of tables. Theorems `masks_iff` and `nodup` establish exactly
which patterns occur and exclude repetitions. For a subset M of L the
closure computed is $L\cap\mathbb Q(M)$. All traces arise this way.
For a full lattice computation one must additionally show that traces
determine the order. A sufficient condition is `CoversRSI`, requiring
representatives of the RSI algebras **of every subquasivariety**, with
irreducibility taken relative to that subquasivariety. Theorems
`trace_order` and `trace_unique` supply the implication.

The independent [Python backend](tools/quasi.py) uses Python 3.10+.
Run these commands from the project root with fresh output directories.

```sh
python3 tools/quasi.py tools/pointed.mace4 result --bound 2
python3 tools/quasi.py tools/majority.mace4 result4 --bound 4
python3 tools/test_ua.py -v
python3 tools/test_quasi.py -v
lake env lean Optional/Audit.lean
```

The backend enumerates nonempty finite members through the bound up to
isomorphism. A finite member embeds into a finite product by choosing one
separating homomorphism per unequal pair. Starting with the one-element
empty product, keep successive projection images as subalgebras of the
previous image times one generator. Each image has size at most the final
size. A step preserving size is an isomorphism and can be skipped.
The implementation caches separation data and applies NextClosure.
Computations can be exponential. The Python code and output files are
outside the Lean proof kernel.

The output contains a catalogue, the closed masks with covers, relative
congruences recorded by off-diagonal unordered pairs, and Graphviz files.
Indices start at zero. For the majority example the bound 4 produces 11
tables and 7 traces. Those seven give a lower bound on the number of
subquasivarieties. A larger bound can distinguish further classes.

#### Exact example

For sets with distinguished constants c,d, `Tests.Quasi.pointed_order`
proves that two tables determine inclusion, and `Tests.Quasi.diamond`
proves every class corresponds to a unique pair of bits. The two tables
have size two. In one the constants differ and in the other they agree.
The four classes are the trivial class, the models of $c=d$, the models of
$c=d\Rightarrow x=y$, and all sets with two constants. These are the
[diamond diagram](tools/diamond/traces.svg) and
[table indices](tools/diamond/catalogue.json). Index 0 is the singleton,
1 has distinct constants and 2 has equal constants.

### T. Relative congruence distributivity

[RCD](Equational/RCD.lean) uses the relative lattice throughout. Its
`RD T A` is the distributive law on one relative congruence lattice.
`RCD T` quantifies over all models. Theorem `rcd_iff` characterizes it
by meet-primality of every completely meet-irreducible relative congruence

$$
\alpha\wedge\beta\leq\theta\quad\Longrightarrow\quad
\alpha\leq\theta\ \lor\ \beta\leq\theta.
$$

`Rel.radical` closes ordinary congruences into relative congruences.
It preserves joins. If it also preserves binary meets, ordinary congruence
distributivity implies relative distributivity by `Rel.rd_of_extension`.
The meet condition holds when all quotients stay in the class.
`Tests.Quasi.sets_not_rcd` proves failure on the three-element pure set.

In relative.json, a nonprime witness [i,j,k] records a completely
meet-irreducible i containing the intersection of j and k while containing
neither. A counterexample in a member refutes RCD. A bounded search
without a counterexample proves only the checked instances.

## U. Relative Jonsson lemmas

All new declarations are in `Equational.Quasi`. Let $Q=\operatorname{Mod}(T)$,
$K\subseteq Q$, and write $\mathbb H_r(K)=Q\cap\mathbb H(K)$.
[RelativeJonsson](Equational/RelativeJonsson.lean) proves
$\mathbb V_r(K)=Q\cap\mathbb V(K)=Q\cap\operatorname{Mod}(\operatorname{Id} K)$.
Here the relative variety is generated inside Q. Relative irreducibility
in the following statements always refers to the ambient Q.

| Lean theorem | Hypothesis on an RSI algebra A | Conclusion |
|---|---|---|
| `relative_jonsson` | $Q$ is RCD and $A\in\mathbb V_r(K)$ | $A\in\mathbb H_r\mathbb S\mathbb P_u(K)$ |
| `finite_relative_jonsson` | Same, with a finite family of finite generators | $A\in\mathbb H_r\mathbb S(K)$ |
| `quasi_jonsson` | $A\in\mathbb Q(K)$ | $A\in\mathbb S\mathbb P_u(K)$ |
| `finite_quasi_jonsson` | Same, with a finite family of finite generators | $A\in\mathbb S(K)$ |

For the first result an onto map to an RSI algebra has a completely
meet-irreducible relative kernel. RCD makes this kernel meet-prime.
Agreement on any subset of product coordinates is relative. A proper
filter built from these agreements extends to an ultrafilter whose
agreement kernel lies below the given kernel. In the quasivariety case
one can instead separate a monolith pair directly. This removes both
the RCD hypothesis and the final homomorphic image.

[RelativeVariety](Equational/RelativeVariety.lean) defines the complete
lattice `RelVar T`. The order is detected on ambient RSI members.
Under RCD such members of a binary join already belong to one summand.
Consequently `RelVar.distributive` proves the distributive law. This
conclusion concerns relative varieties. The larger lattice `SubQ T`
allows arbitrary additional quasi-identities.

## W. Admissibility and structural completeness

[Admissibility](Equational/Admissibility.lean) defines admissibility by
substitution of terms on countably many variables. A substitution unifies
the premises when each resulting identity is derivable from the
equational theory of Q. A rule is active if it has such a substitution.
Admissibility requires every unifier to unify the conclusion.

Write $F=F_Q(\omega)$. The following are Lean theorems.

* `admissible_iff` identifies admissibility of a clause with its validity in F.
* `core_le_iff` identifies $\mathbb Q(F)$ as the least subquasivariety
  with the same identities as Q.
* `sc_iff` and `sc_iff_no_proper` characterize structural completeness
  by $Q=\mathbb Q(F)$, equivalently by the absence of a proper
  subquasivariety with the same identities.
* `sc_iff_rsi` characterizes SC by embeddability of every RSI member
  into an ultrapower of F. The class in this criterion is
  $\mathbb S\mathbb P_u(\{F\})$.
* `asc_iff` characterizes almost structural completeness, where only
  active admissible clauses must be derivable, by
  $A\times F\in\mathbb Q(F)$ for every $A\in Q$.

The [worked proofs](Tests/Admissibility.lean) show that pure sets are SC.
Sets with constants c,d are ASC and fail SC. Their free algebra separates
the constants, so $c=d\Rightarrow x=y$ is passive and admissible.
A two-element model interpreting both constants by zero refutes the rule.
`core_node` locates the structural completion at the node generated by
the two-element algebra with distinct constants in the earlier diamond.

### Finite generators and executable rules

[FiniteAdmissibility](Equational/FiniteAdmissibility.lean) proves that
for $Q=\mathbb Q(K)$ and a common bound $n$ on the sizes of the generators,
admissibility is equivalent to validity on $F_Q(n)$. The rank-n algebra
embeds in F and its homomorphisms out of F separate distinct elements.
The proof of `finite_rank_reduction` supplies such a bound for every
finite family of finite algebras. Theorem `sc_rank` reduces SC to
membership of each generator in $\mathbb Q(\{F_Q(n)\})$.

From the project root run

```sh
lake build
lake env lean Optional/Audit.lean
python3 tools/test_admissible.py -v
python3 tools/admissible.py tools/pointed.mace4 tools/pointed-rules.json --sc
```

The [search program](tools/admissible.py) constructs simultaneous term
functions on all generator assignments. The [rules](tools/pointed-rules.json)
use zero-based integer variables and arrays such as `["c"]` and
`["m",0,1]` for applications. A rule has a variable count, a list of
premise pairs and one goal pair. The output lists a countermodel for a
failure of derivability and a substitution for a failure of admissibility.
Activity can also be checked at the chosen positive rank since all
variables in a unifier can be replaced by one variable. The optional
SC check reports an inseparable pair if it fails. Add
`--export free.json` to write the finite free table to a fresh file.

The Python implementation is outside the Lean kernel and assumes a
nonempty finite family of nonempty finite tables in one finite signature.
Assignment counts grow as $|A|^n$ even before closure. The default
`--limit 256` stops the calculation if more than 256 distinct term
functions are found. It does not bound the memory required for assignments
or the time required for exhaustive search. Use small examples.

## Residuated lattices through order five

[ResiduatedLattice](Equational/ResiduatedLattice.lean) declares
`Equational.ResiduatedLattice` using `equational class`. The signature
consists of meet, join, multiplication, left and right residuals and
a monoid identity e. There are no named bounds or designated zero.
Multiplication may be noncommutative and e need not be top. Opposite
multiplications are identified only if the algebras are isomorphic.

The order is defined by meet. The 19 laws comprise eight lattice laws,
three monoid laws and four equations per translation. The theorem
`adjunction_iff` proves the equivalence of the latter four with adjunction.
`left_adj` and `right_adj` give the usual residuation laws.

$$
y\le x\backslash z\quad\Longleftrightarrow\quad
x\cdot y\le z\quad\Longleftrightarrow\quad x\le z/y .
$$

| Size | All | SI | Simple | Commutative SI | Integral SI | Idempotent SI |
|---:|---:|---:|---:|---:|---:|---:|
|1|1|0|0|0|0|0|
|2|1|1|1|1|1|1|
|3|3|3|2|3|2|2|
|4|20|19|13|15|8|7|
|5|149|148|97|99|48|31|
|Total|174|171|113|118|59|41|

The last three columns overlap. At order five the SI reducts are 84 chains,
8 diamonds, 26 pentagons, 11 four-element Boolean lattices with a new top
and 19 with a new bottom. The omitted IDs are RL1-001, RL4-005 and RL5-065.
The first is trivial. Each of the other two has two distinct minimal
nonzero congruences with diagonal intersection.

Open [RL-si.html](Catalogue/RL-si.html) locally for the searchable catalogue.
[RL-si.json](Catalogue/RL-si.json) contains the SI entries.
[RL-all.json](Catalogue/RL-all.json) retains the three exclusions.
[RL-si.csv](Catalogue/RL-si.csv) has one row per SI type.
An operation of arity two has entry (i,j) at offset n*i+j, starting at
zero. The unit is a nullary operation. Congruence arrays give each element
the least label in its block. The monolith is the least nonzero congruence.

### Reproduction and verification

From the project root with Python 3.10+ and the pinned Lean toolchain run

```sh
python3 tools/residuated.py
python3 tools/verify_rl.py
python3 tools/rl_view.py
lake build
lake env lean Optional/Audit.lean
```

The first command regenerates the two JSON files and
[ResiduatedCatalogue](Examples/ResiduatedCatalogue.lean). The third regenerates
the viewer and CSV. The Lean example imports the generated signature
`ResiduatedLattice.Sym`. Use `RL5.irreducibles` for the SI records and
`RL5.Entry.table` to get a framework table. The table strings are in
meet, join, multiplication, left residual, right residual order.
The default build executes all 19 generated laws and compares both the
SI decision and congruence count against each of the 174 records.
`Table.siFrom` reuses a single complete list of compatible kernels.

Every finite lattice has a linear extension with bottom first and top
last. The generator enumerates orders with such a numbering and removes
isomorphic lattice reducts. On a finite lattice a map has a right adjoint
exactly when it preserves binary joins and bottom. Indeed, the right
adjoint at z is the join of the inputs whose outputs are below z.
The generator uses these maps for rows and columns, enforces both unit
laws and associativity, and computes both residuals uniquely. Units are
taken modulo lattice automorphisms, then products modulo the stabilizer
of the unit. The SI test intersects nonzero principal congruences.

The independent verifier instead enumerates all orders on the labelled
interior and fills multiplication cells using monotonicity. It checks
preimages of principal ideals directly, then compares the resulting sets
with the disjoint relabelling orbits of the catalogue. The labelled counts
with endpoints fixed are 1, 1, 3, 39 and 870. It also checks adjunction,
lattice operations and every set partition for compatibility.
The exhaustive enumeration and isomorphism coverage are computational
checks in Python. Lean verifies general lemmas and runs the individual
table checks by evaluation. No Lean theorem of global exhaustion is claimed.
