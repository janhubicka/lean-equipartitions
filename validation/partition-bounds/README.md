# Local validation — uniform partition bounds

15 December 2026; Lean 4.35.0-rc3. All nine dependency source trees match
the locked Git tree revisions; the local path overrides are not committed.

## Scope

- `ClassicalHJ.lean`: Shelah's two-letter collapse proof of the ordinary
  Hales–Jewett bound, with mathlib's combinatorial lines and subspaces.
  The threshold-word argument makes no assertion about fixed density.
- `FiniteRamsey.lean`: end-homogeneous sequence construction, with one
  vector palette for all subsets of the selected prefix.
- `DualFusion.lean` and `DualRamsey.lean`: the empty-constant-alphabet
  case of Shelah, *Primitive recursive bounds for van der Waerden numbers*
  (1988), Theorem 2.2. The colour of a rigid surjection is determined by
  the first occurrence of every label. Ordinary finite Ramsey selects
  positions for the nonzero first occurrences; zero is placed at the
  beginning. This proves `dualRamsey_bounded` at actual witness lengths,
  with a uniform primitive-recursive numerical bound.
- `PartitionBounds.lean`: one application of the bounded dual Ramsey
  theorem and the previously checked bounded prescribed-density tail
  stabilization. All action sizes, reduced denominators, and palette
  cardinalities are bounded explicitly. The arithmetic comparison uses
  monotonicity of the uniform action bound.
- `PartitionStatements.lean`: actual bounds for the homogeneous dual
  Ramsey theorem, all coarsenings with the same profile, and two given
  rational profiles. One function `partitionBudget k D c` suffices;
  D is the output arity for equipartitions and the common denominator
  for rational profiles. Output arity is not independent in the latter.
  The proofs include the one-class/denominator-one cases.

Mathlib's `Primrec` certifies the numerical functions. The existing
`ArithmeticLayer` certificate was extended with parameterized primitive
recursion (with lower-layer data). The same functions have two layers
for ordinary/prescribed-density Hales–Jewett and three for dual Ramsey
and the partition bounds. Shelah's Fact 3 and the usual elementary
base and composition closure imply the paper's G^5/G^6 classification.
The comparison with the standard limited-recursion hierarchy has not
itself been formalized. No hierarchy axioms were added to Lean.

## Checks

All production files are reachable, the hygiene and dependency tree
checks passed, and the complete Lake build and independent statement
checks passed. The log includes named transitive axiom checks for all
new main conclusions and numerical certificates. See the accompanying
logs; the root kernel replay and component replay are separate checks.

The separate transitive axiom inventory passed for 943 accessible
declarations (159 were unavailable for direct enumeration). The only
reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.
All eight changed or new proof modules passed individual kernel replay,
and a fresh kernel replay of the entire Equipartitions import closure
also passed. The checked production sources are identical to
commit 52655eebbbca47881bcbf79f6f5616cb9d4f167e.
