# Verification and proof boundaries

Theorem 1 is proved completely and unconditionally in `Equipartitions.prescribedDensity`. The local gate follows lean-BANANA's audit practice. It checks source hygiene and reachability, the dependency pins, a local Lake build, a separate full-statement elaboration, the transitive axioms of all available project declarations, and a fresh Lean kernel replay of the imported library closure; the individual component modules were also replayed sequentially, including their private data. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

See [the archived validation](../../validation/README.md) and `scripts/verify_local.sh`. Lean's replay is its own kernel rechecking an exported environment; it is not a separate independent implementation of Lean's kernel. The inventory explicitly reports private constants that are not available for direct enumeration from the imported environment, rather than claiming to have directly audited those names.

## Manuscript marks

Mark the unconditional qualitative theorem and its supporting results with revision-pinned source links, using the green BANANA-style checkmark. Where an ancillary claim is not separately expressed in Lean, scope the marker to the verified assertion, or use the orange partial marker. The theorem is not derived from a hypothesis standing in for its own proof. The source correspondence should still be accepted by the authors before public circulation.

## Boundaries

- The quantitative ingredients in Bounds.lean are certified, including a uniform primitive-recursive binary product witness majorant, exact-length reductions, and the density/denominator estimate. The Quantitative modules extend these results to actual lengths through all operations, including the positive-density induction, orbit transfer and amplification. For each fixed finite action, `prescribedDensity_fixedAction_primrec` supplies one primitive-recursive majorant in the target density denominator, colour count and prefix length, for the complete Theorem 1 conclusion. The subsequent Uniform.lean proof verifies a single primitive-recursive bound uniform over group/alphabet sizes, density denominator, colours and prefix length, for all of Theorem 1. ArithmeticLayers.lean certifies two recursion layers over elementary operations, sufficient mathematically for G^5 via the cited closure facts. DualRamsey.lean and PartitionStatements.lean prove uniform primitive-recursive bounds and three-layer certificates for the ordinary dual Ramsey theorem and all partition conclusions. Only the comparison with a formal standard Grzegorczyk hierarchy remains outstanding.
- The extra variants of the product/extension argument for the restricted constant alphabet and unspecified positive density are not separate certified interfaces. The exact fixed-density theorem and its proof do not rely on those additional variants.
- The reverse direction of Claim 2 in the split-letter argument is unnecessary: the verified proof uses only the factorization implication. The stronger converse in the manuscript is not separately formalized.
- The single-tail weighted theorem and its corollaries are unconditional. Theorems 2 and 3 use the proved theorem `finiteDualRamsey`, not a hypothesis. The concluding applications remain outside the checked scope.

No Actions job or public wiki is enabled while the repository is private. These local results are not a claim of author approval for publication.
