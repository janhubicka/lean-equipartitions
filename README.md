# equipartitions-lean

Lean 4 companion and reusable library for [The homogeneous dual Ramsey theorem via Hales–Jewett with prescribed variable density](https://github.com/janhubicka/equipartitions), by Jan Hubička, Matěj Konečný, Miodrag Sokić and Stevo Todorčević.

## Verification status — NOT VERIFIED

This is the initial library scaffold, not a certified proof. The first target is Theorem 1 and all its supporting results in the manuscript through the end of the Hales–Jewett proof. The source baseline is [manuscript commit 89924bb](https://github.com/janhubicka/equipartitions/commit/89924bb98cbf65557902733150fce714edee62b4), file `equipartitions.tex` (blob `1e274bdc23337e1f4669e7828187d93cbff09a4e`). Neither the partite lemma nor the dual Ramsey or primitive-recursive bounds theorems are in the first verification target.

The initial definitions and statement contracts are **uncompiled**. No manuscript theorem is claimed to be checked. The current local execution environment lacks Lean, Lake and Elan, and cannot resolve GitHub or Lean's release download hosts. No GitHub Actions runs are required while the repository is private.

## Library and reproduction

The initial toolchain follows lean-BANANA: Lean 4.35.0-rc3 with mathlib revision `5bd58ac291422a21f412ae354c91e7d172255a2c`. Unlike BANANA, this development should depend directly on mathlib, not on the successor-tree project.

From a local checkout with Elan and access to the dependencies:

```sh
lake update
lake exe cache get
lake build
```

Commit the generated `lake-manifest.json` after successful dependency resolution. Do not treat a successful build of definitions alone as verification of the paper.

- [Statement crosswalk and proof plan](docs/wiki/Formalised-statements.md)
- [Representation and reuse policy](docs/wiki/Mathematical-representations.md)
- [Verification and proof boundaries](docs/wiki/Verification-and-proof-boundaries.md)

The documentation in `docs/wiki/` is intended to become the version-controlled source of a GitHub Wiki, following the organization of lean-BANANA.

## AI assistance

This initial development is assisted by ChatGPT. A release disclosure, software citation and author acceptance of the manuscript-to-Lean correspondence must be agreed before publication; none is asserted here.
