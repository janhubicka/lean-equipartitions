# Local validation — 15 December 2026

Lean 4.35.0-rc3. This run used source archives downloaded by the Git revisions
in the lockfile. We compared the Git tree hashes of all nine extracted source
trees with the trees at those commits (excluding Lake outputs and the generated
ProofWidgets widget/package-lock.json.hash). See source.log. For the local
build Lake used path overrides pointing to those trees, hence the manifest
warning. The committed manifest is unchanged. The source hygiene and import
reachability portion of scripts/check_source.py ran separately from this
archive check. For regular Git checkouts use scripts/verify_local.sh.

- build.log: incremental Lake build with the pinned mathlib cache.
- statements.log: independent expanded Theorem 1 statement, count identities,
  partition theorem signatures, finite dual Ramsey statement and named axiom checks.
- project-axioms.tsv: 284 available declarations checked for dependencies on
  other than propext, Classical.choice and Quot.sound; 79 unavailable for
  direct inventory in the imported environment.
- kernel-replay.log and module-replay.log: fresh replay of the root and
  sequential replay of all 15 components with their private parts.
  The replay uses Lean's own kernel, not an independent implementation.

Theorems 1–3, the uniform partite lemma and Fact 1 are unconditional.
The proof of Fact 1 uses mathlib’s ordinary Hales–Jewett theorem.

## Supplemental extensions

The logs above refer to commit a689536659398f2994b6893f2315b764be5ad90a
(the manuscript's pinned validation snapshot). The new character-density
and weighted word/fusion extensions were checked separately; see
[extensions/README.md](extensions/README.md). Their addition does not
change any of the earlier proof modules.

## Single-tail proof and quantitative ingredients

See [fusion-bounds](fusion-bounds/README.md) for the updated source,
statements, local checks and precise boundary of the quantitative validation.

## Tagged quantitative witness bounds

See [tagged-bounds](tagged-bounds/README.md) for the later local checks
of the full prescribed-density bound with fixed finite action. Uniformity
in group and alphabet cardinality is not yet proved.

## Uniform prescribed-density witness bounds

See [uniform-bounds](uniform-bounds/README.md) for the later local checks
of the uniform primitive-recursive bound for all finite actions, and the
two-layer arithmetic certificate for the G^5 conclusion. The hierarchy
comparison and quantitative dual Ramsey/partition estimates remain separate.

## Uniform partition witness bounds

See [partition-bounds](partition-bounds/README.md) for the later local
checks of the uniform ordinary Hales–Jewett, finite Ramsey, dual Ramsey,
weighted profile, and equipartition bounds. The two-/three-layer
arithmetic certificates cover the estimates in Theorem 4; the formal
comparison with the standard hierarchy remains separate.
