# equipartitions-lean

Lean 4 companion and reusable library for [The homogeneous dual Ramsey theorem via Hales–Jewett with prescribed variable density](https://github.com/janhubicka/equipartitions), by Jan Hubička, Matěj Konečný, Miodrag Sokić and Stevo Todorčević.

## Verified scope

**Theorem 1 (Hales–Jewett with prescribed variable density) is machine-checked, unconditionally.** The exported theorem is [`Equipartitions.prescribedDensity`](Equipartitions/HalesJewett/PrescribedDensity.lean#L335), with the exact contract [`PrescribedDensity`](Equipartitions/HalesJewett/Statements.lean#L69). It covers any finite mathlib group acting on a finite nonempty alphabet, without faithfulness or transitivity assumptions, and includes the prefix, exact rational density, orbitwise homogeneity, uniform formal-variable frequencies and uniform constant frequencies for every action.

[Tail stabilization](Equipartitions/Partite.lean#L176) is unconditional, even when the prefix does not use the whole alphabet. Reading one coordinate of each block suffices. The older uniform partite interface is retained as a consequence.

[Theorems 2 and 3](Equipartitions/WeightedProfiles.lean#L495) are unconditional consequences of the manuscript’s new weighted completion proof; the older statements in Profiles.lean are retained. [Fact 1](Equipartitions/Dual.lean#L298) is proved from mathlib’s ordinary Hales–Jewett theorem by induction on the number of classes. A monochromatic line makes the last choice irrelevant whenever all labels have already appeared. Stabilizing the first occurrence of the last label then reduces the problem to pigeonhole. The proof covers all coarsenings, not only a selected family of mergers. Theorem 3 uses integer numerators with a common denominator for rational profiles.

The [statement crosswalk](docs/wiki/Formalised-statements.md) describes the proofs and their correspondence to the paper. See [local validation](validation/README.md) for the exact checks. The quantitative estimates now include uniform primitive-recursive bounds for Theorems 1–3 (see below); the fully formal Grzegorczyk-class comparison and concluding applications are not certified. The extra restricted-constant-alphabet and unspecified-positive-density variants of the product argument are not separately certified.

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

The subsequent [uniformity proof](Equipartitions/Quantitative/Uniform.lean) removes the fixed-action restriction:

- `RankedExpr` adds an explicit rank to length certificates. The rank is additive under composition and increases by only the relevant cardinality under extension and expansion.
- `ranked_coordinate_and_symmetric` and `ranked_regular_good` bound the rank in the positive-density induction purely in terms of the group cardinality. A one-colour witness bounds its density denominator.
- `rankedBudget` evaluates all certificates of bounded rank using a single fixed monotone numerical step. `primrec_uniformActionBudget` and `prescribedDensity_uniform_bounded` together prove a common primitive-recursive majorant for the entire Theorem 1 conclusion, in (group size, alphabet size, reduced density denominator, colours, prefix length). The orbit count is absorbed into the alphabet size.
- [`layer_uniformActionBudget`](Equipartitions/Quantitative/ArithmeticLayers.lean) checks a two-layer recursion certificate over elementary arithmetic for this same bound. Under the standard hierarchy closure facts cited in the manuscript this suffices for the G^5 estimate. The arithmetic-layer predicate is a syntactic certificate, **not** a formal definition of the Grzegorczyk classes; the comparison with the standard hierarchy has not independently been formalized in Lean.

The quantitative dual Ramsey and partition bounds are now checked as well:

- [ClassicalHJ.lean](Equipartitions/Quantitative/ClassicalHJ.lean) gives an explicit ordinary Hales–Jewett length bound by Shelah's two-letter collapse, using mathlib's combinatorial lines and subspaces. No fixed density for ordinary variables is assumed.
- [FiniteRamsey.lean](Equipartitions/Quantitative/FiniteRamsey.lean) uses ordinary end-homogeneous sequence selection to bound finite subset Ramsey.
- [DualFusion.lean](Equipartitions/Quantitative/DualFusion.lean) and [DualRamsey.lean](Equipartitions/Quantitative/DualRamsey.lean) formalize the empty-constant-alphabet case of Shelah's 1988 Theorem 2.2: stabilize first occurrences, then apply finite Ramsey on their increasing positions. The bound is uniform and has a three-layer certificate.
- [PartitionBounds.lean](Equipartitions/Quantitative/PartitionBounds.lean) uses the already verified tail reduction and prescribed-density bound; [PartitionStatements.lean](Equipartitions/Quantitative/PartitionStatements.lean) proves the three manuscript partition conclusions with the common bound `partitionBudget k D c` (D = m for equipartitions; D is the common denominator for rational profiles). `primrec_partitionBudget` and `layer_partitionBudget` check primitive recursiveness and three recursion layers for that same bound.

All primitive-recursive assertions of Theorem 4 and the numerical recursion-layer estimates are thus checked. The comparison with a formal definition of the standard Grzegorczyk hierarchy remains outside the certificate; the manuscript's G^5/G^6 conclusions follow from the cited closure facts. The hierarchy comparison is the remaining partial-validation boundary.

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
