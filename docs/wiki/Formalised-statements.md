# Statement crosswalk

Mathematical source: `janhubicka/equipartitions@89924bb98cbf65557902733150fce714edee62b4:equipartitions.tex` (blob `1e274bdc23337e1f4669e7828187d93cbff09a4e`). Stable LaTeX labels are used rather than mutable theorem numbers. Names below are in namespace `Equipartitions`.

| Manuscript | Lean declarations | Coverage |
| --- | --- | --- |
| Word notation; `def:relative-hj`, `def:good` | `VariableWord.eval`, `VariableWord.density`, `Insensitive`, `Good`, `GoodAction` | Exact named-symbol interpretation and rational density; independently checked against finite-position filters |
| `lem:products` | [`OneWordInsensitive.insensitive`](../../Equipartitions/HalesJewett/Products.lean#L109) | Fixed-density product assertion; reverse implication `Insensitive.oneWord` |
| Observation following `lem:products` | [`OneWordInsensitive.extend`](../../Equipartitions/HalesJewett/Composition.lean#L59) | Basic extension property; the extra constant-alphabet restriction, though used by the construction, is not a separate formal statement |
| `lem:disjoint` | [`binary_insensitive`](../../Equipartitions/HalesJewett/Involution.lean#L48), [`two_element_regular`](../../Equipartitions/HalesJewett/Involution.lean#L77) | Binary coordinate-projection proof, exact density 1/2, arbitrary mathlib group of order two |
| Relabeling observation | [`Insensitive.relabel`](../../Equipartitions/HalesJewett/Composition.lean#L48), `OneWordInsensitive.mono_family`, `OneWordInsensitive.mono_rel` | Relabeling, including noninjective name maps and a weaker input relation |
| `lem:composition` | [`Insensitive.compose_quotient`](../../Equipartitions/HalesJewett/Composition.lean#L137), `Insensitive.compose` | Exact product density; quotient version and a general representative-map version; composite names are pairs |
| `cor:joins` | [`Insensitive.join`](../../Equipartitions/HalesJewett/Composition.lean#L149), [`insensitive_finset_sup`](../../Equipartitions/HalesJewett/Actions.lean#L51), `Insensitive.transfer_class`, `Insensitive.transfer`, `Insensitive.transfer_transitive`, `Insensitive.product`, `involution_insensitive` | Join and finite-union constructions in the more general named-family form, exact orbit-power transfer, product goodness, involutions. The paper's generated-group formulation follows by enlarging the family. |
| `lem:positive` (A) | [`rearrangementProjections_good`](../../Equipartitions/HalesJewett/Positive.lean#L355), `coordinate_good` | Exact range alphabet and rearrangement-class domain; more general arbitrary rearranged-row family |
| `lem:positive` (B) | [`symmetric_good`](../../Equipartitions/HalesJewett/Positive.lean#L368), `coordinate_and_symmetric` | Regular symmetric-group actions; simultaneous induction with the coordinate assertion |
| `cor:positive` | [`regular_good`](../../Equipartitions/HalesJewett/Positive.lean#L375) | Regular action of every finite group |
| `lem:match` | [`Insensitive.amplify`](../../Equipartitions/HalesJewett/Amplification.lean#L32), `amplifyLetter_eval`, `Insensitive.amplify_iterate`, `Insensitive.orbit_density_gt` | Unified identity, exact amplified density, iteration and orbitwise high density |
| `thm:dense` | [`prescribedDensity`](../../Equipartitions/HalesJewett/PrescribedDensity.lean#L161), `prescribed_at` | Full unconditional statement; final balancing and prefix preservation |

## Correspondence and simplifications

1. The witness length is always chosen before the coloring, including before any arbitrary prescribed prefix is supplied. The formal variables are sum tags; their interpretation need not be injective and may even be constant.
2. Nonempty arbitrary finite position types are used internally. The product proof uses the right-to-left product argument by induction, repeating the earlier blocks and new block to the product of the two lengths. Finite-type equivalences transfer these constructions to `Fin n` without changing counts.
3. `word_orbit_iff` proves that equal contents are exactly the orbit relation of the coordinate permutations. For the split-letter argument, `split_factor` establishes the implication actually used: equal letters or the chosen pair give the same quotient class. `Function.FactorsThrough` supplies the map out of the collapsed alphabet. The converse in the paper's Claim 2 is not needed and is not asserted. The two-block action is represented by the two mathlib permutations and the exchange bit, avoiding a separate wreath-product implementation. `splitWord_density`, `eval_splitWord` and `Insensitive.expand` check the flattening and density.
4. The stabilizer argument uses mathlib's `Option` permutation decomposition (`map_equiv_removeNone`) and `Equiv.Perm`, with left multiplication and the inverse-coordinate action. It does not assume the stabilizer is normal.
5. The two substitution identities for amplification are combined into `amplifyLetter_eval`. They hold for noncommutative groups. The vector coloring records all independent right multiplications before choosing the inner words.
6. Symmetrization uses the left action of each group element on the alphabet and left multiplication of every formal group label. Balanced padding is built by a permutation extending the injection of the prescribed prefix into the uniform multiset of letters. The exact density, counts, and order of the prefix are proved.

Not covered: primitive-recursive estimates (including their extended product bounds), the only-positive-density and restricted-constant-alphabet ancillary variants of the product lemma, the partite lemma, either dual Ramsey theorem, and the concluding applications.
