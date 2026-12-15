# Statement crosswalk

Statement baseline: `janhubicka/equipartitions@e55f5e2701d4aa669b57e88c4ad07141f2940a46:equipartitions.tex` (blob `6e6adb3f99c98f1e081cd71cb8cf0bdd3ff0dcb5`), containing the new weighted parameter-word proof. Stable LaTeX labels are used rather than mutable theorem numbers. Names below are in namespace `Equipartitions`.

| Manuscript | Lean declarations | Coverage |
| --- | --- | --- |
| Word notation; `def:relative-hj`, `def:good` | `VariableWord.eval`, `VariableWord.density`, `Insensitive`, `Good`, `GoodAction` | Exact named-symbol interpretation and rational density; independently checked against finite-position filters |
| `lem:products` | [`OneWordInsensitive.insensitive`](../../Equipartitions/HalesJewett/Products.lean#L129) | Fixed-density product assertion; reverse implication `Insensitive.oneWord` |
| Observation following `lem:products` | [`OneWordInsensitive.extend`](../../Equipartitions/HalesJewett/Composition.lean#L59) | Basic extension property; the extra constant-alphabet restriction, though used by the construction, is not a separate formal statement |
| `lem:disjoint` | [`binary_insensitive`](../../Equipartitions/HalesJewett/Involution.lean#L82), [`two_element_regular`](../../Equipartitions/HalesJewett/Involution.lean#L90) | Binary coordinate-projection proof, exact density 1/2, arbitrary mathlib group of order two |
| Relabeling observation | [`Insensitive.relabel`](../../Equipartitions/HalesJewett/Composition.lean#L48), `OneWordInsensitive.mono_family`, `OneWordInsensitive.mono_rel` | Relabeling, including noninjective name maps and a weaker input relation |
| `lem:composition` | [`Insensitive.compose_quotient`](../../Equipartitions/HalesJewett/Composition.lean#L137), `Insensitive.compose` | Exact product density; quotient version and a general representative-map version; composite names are pairs |
| `cor:joins` | [`Insensitive.join`](../../Equipartitions/HalesJewett/Composition.lean#L149), [`insensitive_finset_sup`](../../Equipartitions/HalesJewett/Actions.lean#L51), `Insensitive.transfer_class`, `Insensitive.transfer`, `Insensitive.transfer_transitive`, `Insensitive.product`, `involution_insensitive` | Join and finite-union constructions in the more general named-family form, exact orbit-power transfer, product goodness, involutions. The paper's generated-group formulation follows by enlarging the family. |
| `lem:positive` (A) | [`rearrangementProjections_good`](../../Equipartitions/HalesJewett/Positive.lean#L355), `coordinate_good` | Exact range alphabet and rearrangement-class domain; more general arbitrary rearranged-row family |
| `lem:positive` (B) | [`symmetric_good`](../../Equipartitions/HalesJewett/Positive.lean#L368), `coordinate_and_symmetric` | Regular symmetric-group actions; simultaneous induction with the coordinate assertion |
| `cor:positive` | [`regular_good`](../../Equipartitions/HalesJewett/Positive.lean#L375) | Regular action of every finite group |
| `lem:match` | [`Insensitive.amplify`](../../Equipartitions/HalesJewett/Amplification.lean#L32), `amplifyLetter_eval`, `Insensitive.amplify_iterate`, `Insensitive.orbit_density_gt` | Unified identity, exact amplified density, iteration and orbitwise high density |
| `thm:dense` | [`prescribedDensity`](../../Equipartitions/HalesJewett/PrescribedDensity.lean#L335), `prescribed_at` | Full unconditional statement; final balancing and prefix preservation |
| Tail stabilization | [`tailStabilization`](../../Equipartitions/Partite.lean#L176), `tailStabilization_at`, `readAt_uniform` | Unconditional. One prescribed-density application at the same witness length; the prefix need not be surjective. |
| `fact:dual-ramsey` | [`finiteDualRamsey`](../../Equipartitions/Dual.lean#L298) | From mathlib’s `Combinatorics.Line.exists_mono_in_high_dimension`. |
| `thm:main` | [`homogeneous_via_weighted`](../../Equipartitions/WeightedProfiles.lean#L512) | Direct consequence of weighted completion. |
| `thm:profiles` | [`profileCoarsenings_via_weighted`](../../Equipartitions/WeightedProfiles.lean#L495), [`twoProfiles_via_weighted`](../../Equipartitions/WeightedProfiles.lean#L527) | Direct consequences of weighted completion, including all coarsenings. |
| `thm:weighted-words` | [`weightedWords`](../../Equipartitions/WeightedProfiles.lean#L328), `finiteDualFusion`, `weightedProfiles_at` | Factored class-map form; ordinary dual fusion, one tail stabilization, weighted completion. |
| `thm:bounds` | [`Bounds.lean`](../../Equipartitions/Bounds.lean), `prescribed_at_exact` | Uniform primitive-recursive bounds and two-/three-layer arithmetic certificates in Quantitative/Uniform.lean and Quantitative/PartitionStatements.lean; only the comparison with the standard hierarchy remains unformalized. |

## Correspondence and simplifications

1. The witness length is always chosen before the coloring, including before any arbitrary prescribed prefix is supplied. The formal variables are sum tags; their interpretation need not be injective and may even be constant.
2. Nonempty arbitrary finite position types are used internally. The product proof uses the right-to-left product argument by induction, repeating the earlier blocks and new block to the product of the two lengths. Finite-type equivalences transfer these constructions to `Fin n` without changing counts.
3. `word_orbit_iff` proves that equal contents are exactly the orbit relation of the coordinate permutations. For the split-letter argument, `split_factor` establishes the implication actually used: equal letters or the chosen pair give the same quotient class. `Function.FactorsThrough` supplies the map out of the collapsed alphabet. The converse in the paper's Claim 2 is not needed and is not asserted. The two-block action is represented by the two mathlib permutations and the exchange bit, avoiding a separate wreath-product implementation. `splitWord_density`, `eval_splitWord` and `Insensitive.expand` check the flattening and density.
4. The stabilizer argument uses mathlib's `Option` permutation decomposition (`map_equiv_removeNone`) and `Equiv.Perm`, with left multiplication and the inverse-coordinate action. It does not assume the stabilizer is normal.
5. The two substitution identities for amplification are combined into `amplifyLetter_eval`. They hold for noncommutative groups. The vector coloring records all independent right multiplications before choosing the inner words.
6. After symmetrization every variable contributes the same number of occurrences of a given letter at a given input. The contribution from constants is smaller than the original number of variable positions, so reduction modulo that number recovers the constants without knowing the witness. The prefix is completed by `exists_prefix_counts`; `translated_content` proves the counting identity. The stronger `prescribed_at` now requires explicit slack for both recovery and padding.
7. Reading coordinate zero sends a constant block to its first letter and a permutation to the preimage of zero. Equal symbol frequencies imply uniformity separately on the two summands. The density balances them. The case of no tail uses the identity.
8. A partition is its rigid class map. Colors are on all words; a coloring defined only on partitions extends arbitrarily. `Rigid.factor` proves that every class map constant on the fibres arises by a rigid merger. The new proof chooses a prefix by ordinary dual fusion, stabilizes the tail once, then completes to the prescribed profile. It only needs positivity and the sum constraint for the target profile; impossible source profiles give vacuous conclusions.

Not fully covered: the formal hierarchy comparison, the only-positive-density and restricted-constant ancillary variants of the product lemma, and the concluding applications.


## Quantitative fixed-action theorem

`Quantitative/Prescribed.lean` proves `prescribedDensity_fixedAction_primrec`.
For fixed finite G acting on a fixed nonempty finite A, there exists a
mathlib `Primrec` majorant B such that for every 0 < α < 1 and positive
colour count ℓ, the entire conclusion of Theorem 1 holds at some length
N with k < N ≤ B(α.den, ℓ, k). Here α.den is the reduced denominator
and k is the prescribed prefix length. The tagged length proof uses
`TaggedAt` and `LengthExpr`; it bounds permissible lengths, not merely
formal expressions unrelated to the witnesses. The global cardinality bound has now been checked too (below).


## Uniform quantitative theorem

`Quantitative/Uniform.lean` proves `primrec_uniformActionBudget` and
`prescribedDensity_uniform_bounded`. Their common function depends only on
|G|, |A|, α.den, ℓ and k. It bounds actual lengths at which all the conclusions
of Theorem 1 hold for every colouring and prefix. In particular it is not
a family of primitive-recursive functions chosen nonuniformly for each action.
`Quantitative/ArithmeticLayers.lean` proves `layer_uniformActionBudget`:
a syntactic certificate using two recursion layers over elementary operations.
The standard hierarchy closure facts imply G^5 from this certificate; the
hierarchy comparison is not itself formalized.

## Uniform partition bounds

The ordinary Hales–Jewett and finite Ramsey bounds in `ClassicalHJ.lean`
and `FiniteRamsey.lean` are combined in `DualFusion.lean`, `DualRamsey.lean`
using Shelah's first-occurrence stabilization. The theorem
`Dual.dualRamsey_bounded` gives actual rigid surjections at a common
length bounded by `Dual.dualBudget`, with three arithmetic layers.
`weightedProfiles_bounded` combines this with the exact-size tail
reduction. Finally `profileCoarsenings_bounded`, `homogeneous_bounded`
and `twoProfiles_bounded` have the exact conclusion of the paper's
Theorems 2–3 with a uniform length bound `partitionBudget k D c`.
`primrec_partitionBudget` and `layer_partitionBudget` verify the bound
and its three-layer certificate. Thus all quantitative recursion
estimates in Theorem 4 are checked; the standard hierarchy comparison
itself remains unformalized.
