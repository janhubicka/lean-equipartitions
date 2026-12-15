# equipartitions-lean

Lean 4 companion and reusable library for [The homogeneous dual Ramsey theorem via Hales–Jewett with prescribed variable density](https://github.com/janhubicka/equipartitions), by Jan Hubička, Matěj Konečný, Miodrag Sokić and Stevo Todorčević.

## Verified scope

**Theorem 1 (Hales–Jewett with prescribed variable density) is machine-checked, unconditionally.** The exported theorem is [`Equipartitions.prescribedDensity`](Equipartitions/HalesJewett/PrescribedDensity.lean#L306), with the exact contract [`PrescribedDensity`](Equipartitions/HalesJewett/Statements.lean#L69). It covers any finite mathlib group acting on a finite nonempty alphabet, without faithfulness or transitivity assumptions, and includes the prefix, exact rational density, orbitwise homogeneity, uniform formal-variable frequencies and uniform constant frequencies for every action.

[The uniform partite lemma](Equipartitions/Partite.lean#L162) is also unconditional. Reading one coordinate of each block suffices. The equal frequencies of the formal permutation symbols matter here.

[Theorems 2 and 3](Equipartitions/Profiles.lean) are unconditional. [Fact 1](Equipartitions/Dual.lean#L298) is proved from mathlib’s ordinary Hales–Jewett theorem by induction on the number of classes. A monochromatic line makes the last choice irrelevant whenever all labels have already appeared. Stabilizing the first occurrence of the last label then reduces the problem to pigeonhole. The proof covers all coarsenings, not only a selected family of mergers. Theorem 3 uses integer numerators with a common denominator for rational profiles.

The [statement crosswalk](docs/wiki/Formalised-statements.md) describes the proofs and their correspondence to the paper. See [local validation](validation/README.md) for the exact checks. The primitive-recursive bounds and concluding applications are not certified. The extra restricted-constant-alphabet and unspecified-positive-density variants of the product argument are not separately certified.

## Further checked extensions

- [CharacterDensity.lean](Equipartitions/HalesJewett/CharacterDensity.lean): arbitrary strictly positive rational constant-letter frequencies, with equal formal group-symbol frequencies and the prescribed prefix.
- [WeightedProfiles.lean](Equipartitions/WeightedProfiles.lean): a direct weighted completion proves all output profiles simultaneously for a fixed number of classes. Finite fusion across arities gives the weighted multidimensional word theorem.
- [Proof note](docs/notes/weighted-word-fusion.md): a one-tail-stabilization version of the argument for the simultaneous word theorem, proposed for discussion with the authors. The Lean proof of simultaneous arities instead composes uniform profile embeddings.

## Use and reproduce

The project uses Lean 4.35.0-rc3 and mathlib revision `5bd58ac291422a21f412ae354c91e7d172255a2c`, as in lean-BANANA. The only direct dependency is mathlib; the lockfile pins its inherited packages. From a local checkout with Elan and dependency access:

```sh
lake exe cache get
lake build
bash scripts/verify_local.sh
```

Import `Equipartitions` for the complete library. `Words.Basic`, `Words.Blocks`, `Words.Rearrangements` and `Words.Frequencies` supply reusable finite-word, substitution and counting machinery; the `HalesJewett` modules provide the insensitivity interface, independent proof operations, symmetric-group induction, amplification and prescribed-density theorem. The Hales–Jewett theorem is universe-polymorphic; the partition API uses finite ordinals and small finite palettes. The induction over finite alphabets takes place in universe zero and is transported by finite-type equivalences.

- [Statement crosswalk](docs/wiki/Formalised-statements.md)
- [Mathematical representations](docs/wiki/Mathematical-representations.md)
- [Verification and proof boundaries](docs/wiki/Verification-and-proof-boundaries.md)

The version-controlled wiki source follows the structure of lean-BANANA. While this repository is private, all checks run locally; no GitHub Actions or public wiki deployment has been enabled.

## AI assistance

This development was assisted by ChatGPT. Release disclosure, software citation, licensing and author acceptance of the manuscript-to-Lean correspondence remain decisions for the authors before public distribution.
