# Statement crosswalk — short arXiv version

The proof audit was aligned with the manuscript at
[`8f4ffbb`](https://github.com/janhubicka/equipartitions/blob/8f4ffbb21eb2525279f93204d0c94b5dcd2fa07e/equipartitions-arxiv.tex).
Section/label references are used to avoid drift from theorem renumbering.
The [current development](https://github.com/janhubicka/lean-equipartitions/tree/main) includes the release API; the manuscript pins the exact checked source commit.

| Manuscript | Lean declaration | Scope |
|---|---|---|
| Theorem 1, prescribed variable density | `prescribedDensity` (`HalesJewett/PrescribedDensity.lean`) | Exact contract in `Statements.lean`; independent expanded signature in the audit. |
| Fact 1, ordinary finite dual Ramsey | `finiteDualRamsey` (`Dual.lean`) | Unconditional in class-map form, from mathlib's Hales–Jewett. |
| Product lemma | `OneWordInsensitive.insensitive`, `products_colors_on` (`HalesJewett/Products.lean`) | Fixed or positive density, and restrictions on constant symbols. |
| Extension observation | `Insensitive.extend_on` (`HalesJewett/Composition.lean`) | Singleton new classes; all constant letters in range of original alphabet. |
| Involution words | `two_element_regular` (`HalesJewett/Involution.lean`) | Regular action, density 1/2. |
| Relabeling | `Insensitive.relabel` (`HalesJewett/Composition.lean`) | Renaming/adding maps, with relation allowed to be smaller than pullback. |
| Composition | `Insensitive.compose_quotient` (`HalesJewett/Composition.lean`) | Formal pairs of names and quotient map, product density. |
| Joins and unions | `Insensitive.join`, `insensitive_finset_sup` | Named composites, finite invariant joins and product of densities. |
| Transfer | `Insensitive.transfer`, `Insensitive.transfer_transitive` | Regular action to arbitrary orbits, power of density. |
| Products | `Insensitive.product` | Product family. |
| Involutions | `involution_insensitive` | Arbitrary involution, including fixed points. |
| Coordinate projections and symmetric groups | `rearrangementProjections_good`, `symmetric_good` | Simultaneous induction; the Lean proof uses named composites. |
| Positive density | `regular_good` | Every finite group. |
| Amplification | `Insensitive.amplify` | The single substitution identity and the stated density. |
| Partite lemma | `partiteFin` | Same full-block residue construction; independent explicit fibre-size statement checked. |
| Theorem 2 | `homogeneous`, `homogeneousCoarsenings` | Same direct partite proof (one-class case separate); independent explicit-count, all-coarsenings signature. |
| Conclusion: dyadic obstruction | `Dyadic.witness_divisible` | Same triple colouring, 60 pairings, count of distinct late-class triples. |
| Conclusion: primitive-recursive bounds | Archived `prescribedDensity_uniform_bounded`, `homogeneous_bounded` and corresponding `primrec` declarations | Separate development; not part of this release build. |

The marker for the dyadic obstruction is limited to the arithmetic
divisibility statement. The subsequent cited consequence for measure
algebras is not formalized. Exact types and checked axiom dependencies
are recorded in [the validation logs](https://github.com/janhubicka/lean-equipartitions/blob/main/validation/README.md).


The release also checks the arbitrary finite color type interface
`prescribedDensity_finite_colors`, the mathlib word and partition
conversions, and the kernel-order characterization `Rigid.ker_le_iff`.
These are library conveniences, not additional claims in the manuscript.
