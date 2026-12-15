# Local validation — tagged quantitative witnesses

15 December 2026; Lean 4.35.0-rc3. All nine dependency source tree
hashes match the committed revisions. The local Lake path overrides
account for the manifest warning; the committed lockfile is unchanged.

## Scope

The tagged witness interface records both an unevaluated formal word and
every ordinary evaluation, without introducing new constant symbols.
Composition, joins, fixed block expansion, product and extension, and
amplification have exact-length lemmas and numerical majorants. The
positive-density induction is repeated with length certificates, using
the same split-letter factorization as the qualitative proof.

For each fixed finite group, `regular_primrec_tagged_bound` supplies an
actual primitive-recursive witness bound at a strictly positive density.
`prescribedDensity_fixedAction_primrec` then supplies a single mathlib
`Primrec` bound for each fixed finite group action on a finite nonempty
alphabet, uniform in the reduced denominator of the target density, the
number of colours, and the prescribed prefix length. All the clauses of
Theorem 1 are present, including orbitwise monochromaticity and both
frequency identities. The bound is on the length at which the conclusion
holds for every colouring and prefix, not merely on a numerical recurrence.

This does not certify the bound uniform in group/alphabet cardinality or
the G^5/G^6 assertions of Theorem 4. The next step is a uniform bound on
length-expression cost, cardinality parameters and initial density
denominator across the positive-density induction. Quantitative dual
Ramsey/Shelah and hierarchy comparison also remain to be formalized.

## Local checks

The full Lake build, source hygiene and import reachability, all nine
dependency tree comparisons, expanded statement checks, and kernel replay
of each new module and the reused Positive module passed. See the logs.
The named quantitative theorems depend only on propext, Classical.choice
and Quot.sound. The replay uses Lean's own kernel.

The separate transitive axiom inventory also passed for 564 accessible
declarations, with 126 names unavailable for direct enumeration. A fresh
kernel replay of the entire library closure passed. Both logs are archived.
The source is identical to commit 8542a31ab22a5614a052812b26a8e023c0a27bb9,
the revised manuscript's pinned validation snapshot.
