# equipartitions-lean

Lean 4 companion and reusable library for [The homogeneous dual Ramsey theorem via Hales–Jewett with prescribed variable density](https://github.com/janhubicka/equipartitions), by Jan Hubička, Matěj Konečný, Miodrag Sokić and Stevo Todorčević.

## Verified scope

**Theorem 1 (Hales–Jewett with prescribed variable density) is machine-checked, unconditionally.** The exported theorem is [`Equipartitions.prescribedDensity`](Equipartitions/HalesJewett/PrescribedDensity.lean#L161), with the exact contract [`PrescribedDensity`](Equipartitions/HalesJewett/Statements.lean#L69). It covers any finite mathlib group acting on a finite nonempty alphabet, without faithfulness or transitivity assumptions, and includes the prefix, exact rational density, orbitwise homogeneity, uniform formal-variable frequencies and (for transitive actions) uniform constant frequencies.

The proof follows the current manuscript, rather than invoking an older Hales–Jewett theorem. Its source baseline is [manuscript commit 89924bb](https://github.com/janhubicka/equipartitions/commit/89924bb98cbf65557902733150fce714edee62b4), file `equipartitions.tex` (blob `1e274bdc23337e1f4669e7828187d93cbff09a4e`). The build, explicit statement comparison, transitive axiom inventory and fresh Lean kernel replay and sequential component replay passed locally. No new axioms or proof holes are used. See [validation](validation/README.md) for the exact checks.

The partite lemma, dual Ramsey theorems, primitive-recursive bounds and concluding applications are not formalized in this first version. The extra restricted-constant-alphabet and unspecified-positive-density variants of the product argument are not separately certified.

## Use and reproduce

The project uses Lean 4.35.0-rc3 and mathlib revision `5bd58ac291422a21f412ae354c91e7d172255a2c`, as in lean-BANANA. The only direct dependency is mathlib; the lockfile pins its inherited packages. From a local checkout with Elan and dependency access:

```sh
lake exe cache get
lake build
bash scripts/verify_local.sh
```

Import `Equipartitions` for the complete library. `Words.Basic`, `Words.Blocks`, `Words.Rearrangements` and `Words.Frequencies` supply reusable finite-word, substitution and counting machinery; the `HalesJewett` modules provide the insensitivity interface, independent proof operations, symmetric-group induction, amplification and prescribed-density theorem. All proofs are universe-polymorphic at the public theorem interfaces. The induction over finite alphabets takes place in universe zero and is transported by finite-type equivalences.

- [Statement crosswalk](docs/wiki/Formalised-statements.md)
- [Mathematical representations](docs/wiki/Mathematical-representations.md)
- [Verification and proof boundaries](docs/wiki/Verification-and-proof-boundaries.md)

The version-controlled wiki source follows the structure of lean-BANANA. While this repository is private, all checks run locally; no GitHub Actions or public wiki deployment has been enabled.

## AI assistance

This development was assisted by ChatGPT. Release disclosure, software citation, licensing and author acceptance of the manuscript-to-Lean correspondence remain decisions for the authors before public distribution.
