# Contributing

Choose the closest [subject](Overview.md). Import the specific modules
used by your proof, then add the file to the corresponding subject
umbrella. Keep declaration generators in [Derive](../UniversalAlgebra/Derive)
and Mathlib dependencies in [MathlibBridge](../MathlibBridge).

Place worked examples in [Examples](../Examples) and regression checks
in [Tests](../Tests). Lake discovers nested modules in both directories.
The [compatibility test](../Tests/Compatibility.lean) checks the short module paths under the new namespace.
The [Compat](../Compat) directory supplies forwarding imports through
the Legacy Lake library. Keep mathematical declarations in their subject
files to avoid duplicating them.

Run these checks from the project root.

```sh
lake build
python3 -m unittest discover -s tools -p 'test_*.py'
lake env lean Tests/Audit.lean
```

For changes affecting Mathlib, also run the [bridge checks](Mathlib.md).
Keep catalogue links stable and update the generator alongside changes to
generated files.
