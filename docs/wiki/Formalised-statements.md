# Statement crosswalk and implementation plan

Baseline: `janhubicka/equipartitions@89924bb98cbf65557902733150fce714edee62b4:equipartitions.tex`.

Use stable LaTeX labels rather than theorem numbers, because numbering can change while the proofs are edited. The names below are proposed module responsibilities, not claims that those Lean endpoints already exist.

| Manuscript location | Required result | Proposed module | Status |
| --- | --- | --- | --- |
| Introduction, variable-word notation; `def:relative-hj`, `def:good` | Named-map words, exact rational density, product insensitivity, goodness | Words.Basic; HalesJewett.Statements | Interface drafted, uncompiled |
| `lem:products` | One-word insensitivity implies simultaneous product insensitivity at the same density | HalesJewett.Product | Pending |
| Observation after `lem:products` | Extension to singleton new classes, original constant alphabet retained | HalesJewett.Extension | Pending |
| `lem:disjoint` | Binary involution at density 1/2 via distinct coordinate projections on the binary cube | HalesJewett.Involution | Pending |
| Relabeling observation | Pullback equivalences, output maps, extension and renaming of the named family | HalesJewett.Relabel | Pending |
| `lem:composition` | Named composition through a quotient, density product, simultaneous colors | HalesJewett.Composition | Pending |
| `cor:joins` | Joins, invariant unions, transfer, products, involutions | HalesJewett.Actions | Pending |
| `lem:positive` (A) | Goodness of coordinate projections on rearrangement classes | HalesJewett.PositiveDensity | Pending |
| `lem:positive` (B) | Goodness of regular symmetric-group actions | HalesJewett.PositiveDensity | Pending |
| `cor:positive` | Regular action of any finite group is good | HalesJewett.PositiveDensity | Pending |
| `lem:match` | Density amplification via the two substitution identities and simultaneous colorings | HalesJewett.Amplification | Pending |
| `thm:dense` | All orbit, density, prefix and frequency assertions; no additional hypotheses | HalesJewett.Main | Contract drafted, proof pending |

## Important correspondence tests

- A finite family has a finite type of **names** with an interpretation into maps; names need not give distinct maps. A tagged constant map still counts as a variable.
- In composition, use pairs of names for composite maps. The outer quotient family retains the original names even when interpreted maps coincide.
- Do not let the common witness length depend on the coloring, prefix, or input tuple.
- Verify the binary proof using the coordinate projections currently in the manuscript, not its deleted disjoint-set proof.
- In the simultaneous induction, prove the exact equivalence in Claim 2: quotient classes coincide precisely for identical selected letters or the selected pair a,b. Keep the common-content argument and explicit expansion of the symbols into projection-variable words.
- The amplification proof must work for noncommutative groups. Right multiplication on evaluated blocks is distinct from the left action used to interpret variables. Verify both identities in the manuscript.
- The last step must handle several orbits, exact rational density, an arbitrary constant prefix, and equal counts of formal variables even for nonfaithful actions. Constant counts are additionally uniform in the transitive case.
- Use the manuscript's direct elementary argument. Earlier formalizations may be mined for small lemmas, but the final proof must have an explicit crosswalk to this version; do not import an older end-to-end theorem as an opaque substitute.

The partite lemma, homogeneous dual Ramsey, rational class-size theorem, primitive-recursive estimates and concluding applications are out of scope in this first pass.
