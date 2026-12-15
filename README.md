# equipartitions-lean

Lean 4 companion and reusable library for [The homogeneous dual Ramsey theorem via Hales–Jewett with prescribed variable density](https://github.com/janhubicka/equipartitions), by Jan Hubička, Matěj Konečný, Miodrag Sokić and Stevo Todorčević.

## Verified scope

**Theorem 1 (Hales–Jewett with prescribed variable density) is machine-checked, unconditionally.** The exported theorem is [`Equipartitions.prescribedDensity`](Equipartitions/HalesJewett/PrescribedDensity.lean#L335), with the exact contract [`PrescribedDensity`](Equipartitions/HalesJewett/Statements.lean#L69). It covers any finite mathlib group acting on a finite nonempty alphabet, without faithfulness or transitivity assumptions, and includes the prefix, exact rational density, orbitwise homogeneity, uniform formal-variable frequencies and uniform constant frequencies for every action.

[Tail stabilization](Equipartitions/Partite.lean#L176) is unconditional, even when the prefix does not use the whole alphabet. Reading one coordinate of each block suffices. The older uniform partite interface is retained as a consequence.

[Theorems 2 and 3](Equipartitions/WeightedProfiles.lean#L495) are unconditional consequences of the manuscript’s new weighted completion proof; the older statements in Profiles.lean are retained. [Fact 1](Equipartitions/Dual.lean#L298) is proved from mathlib’s ordinary Hales–Jewett theorem by induction on the number of classes. A monochromatic line makes the last choice irrelevant whenever all labels have already appeared. Stabilizing the first occurrence of the last label then reduces the problem to pigeonhole. The proof covers all coarsenings, not only a selected family of mergers. Theorem 3 uses integer numerators with a common denominator for rational profiles.

The [statement crosswalk](docs/wiki/Formalised-statements.md) describes the proofs and their correspondence to the paper. See [local validation](validation/README.md) for the exact checks. The quantitative estimates include a primitive-recursive bound for each fixed finite action (see below); the final uniform primitive-recursive and Grzegorczyk-class bounds and concluding applications are not certified. The extra restricted-constant-alphabet and unspecified-positive-density variants of the product argument are not separately certified.

## Further checked extensions

- [CharacterDensity.lean](Equipartitions/HalesJewett/CharacterDensity.lean): arbitrary strictly positive rational constant-letter frequencies, with equal formal group-symbol frequencies and the prescribed prefix.
- [WeightedProfiles.lean](Equipartitions/WeightedProfiles.lean): a direct weighted completion proves all output profiles simultaneously for a fixed number of classes. Ordinary dual Ramsey fusion followed by a single tail stabilization gives the weighted multidimensional word theorem.
- [Proof note](docs/notes/weighted-word-fusion.md): the one-tail-stabilization argument, now formalized in `weightedWords`.

## Quantitative verification

[Bounds.lean](Equipartitions/Bounds.lean) uses mathlib’s `Primrec`:

- `binary_at`, `products_step`, `products_bounded`, `binary_products_bounded` and `primrec_binary_product_bound`: actual binary projection and rectangular product witness lengths and a uniform primitive-recursive majorant.
- `prescribed_at_exact` gives the actual padded length `(k+1)|A|QL|G|`, where `P/Q = α/γ` and `L` is an insensitive witness length at density `γ`.
- `quantitative_orbit_density`: explicitly enough amplification steps for the required density gap and a reduced-denominator bound, given a bound on the initial density denominator. The tagged witness recurrences below bound the lengths of those iterations as well.
- `tailStabilization_at` and `weightedProfiles_from_density`: the exact-length reduction from a dual Ramsey witness and one prescribed-density witness to a weighted partition witness, including the palette cardinalities from the paper.
- Primitive recursiveness of the padding, palette size, numerical amplification count, and a budget of iterations of a fixed primitive-recursive function.

The new [Quantitative](Equipartitions/Quantitative) modules establish:

- `TaggedAt`: one family of witnesses works for a palette that can inspect either each formal word or its evaluation. Exact-length extension, composition, products, block expansion, joins, and amplification preserve this stronger interface.
- `LengthExpr`: records the positive-density induction as a finite expression of actual witness-length operations, with primitive-recursive evaluation for each fixed expression.
- [`regular_primrec_tagged_bound`](Equipartitions/Quantitative/Positive.lean): each fixed finite group has a positive rational density and a primitive-recursive majorant for the common witness length.
- [`prescribedDensity_fixedAction_primrec`](Equipartitions/Quantitative/Prescribed.lean): for every fixed finite group action on a nonempty finite alphabet, a single primitive-recursive function of (density denominator, colours, prefix length) bounds actual lengths satisfying the complete Theorem 1 conclusion. It includes the amplification count, transfer to orbits, denominator bound and exact padding.

This is not yet a primitive-recursive majorant *uniform in the group and alphabet sizes*. The size/parameter and initial-density denominator estimates for the positive proof expressions still need to be propagated uniformly through the symmetric-group induction; Shelah's quantitative Graham–Rothschild bound and the Grzegorczyk hierarchy estimates are likewise outstanding.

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
