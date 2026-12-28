# Mathlib interoperability

The [bridge](../MathlibBridge) has its own Lake configuration and pins
Mathlib to the Lean toolchain used by the core. From the repository root run

```sh
cd MathlibBridge
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

- [Bridge](../MathlibBridge/Bridge.lean) translates signatures and theories
  into Mathlib first-order logic. See `universalTheory_correct` for the
  satisfaction equivalence.
- [Categories](../MathlibBridge/Categories.lean) treats structures with relations.
- [MathlibCategory](../MathlibBridge/Adapters/MathlibCategory.lean) equips
  equational algebras with a concrete category. [FreeAdjunction](../MathlibBridge/Adapters/FreeAdjunction.lean)
  proves the free algebra functor is left adjoint to the forgetful functor.
  See the [band examples](../MathlibBridge/Adapters/CategoryExamples.lean).

The default bridge build checks the adapters and their legacy `Optional.*`
imports. Use `Adapters.FreeAdjunction` in new code inside this package.
