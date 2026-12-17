# Downstream example package

This is a minimal, independent Lake consumer of the repository (using a path
dependency so the examples test the exact checkout). From this directory:

```sh
lake update
lake exe cache get
lake build
```

For a project outside this repository use the same toolchain as the library
and replace the path dependency in `lakefile.toml` with a Git dependency at
the commit linked in the manuscript. The package name is
`lean-equipartitions`; Lean module names begin with `Equipartitions`.

The examples use narrow imports, the arbitrary-universe dual Ramsey
statement, the natural permutation action, mathlib's combinatorial lines and
the finite-partition interoperability theorem. They are also elaborated
individually by the root verification script.
