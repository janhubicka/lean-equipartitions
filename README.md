# Equipartitions — Lean companion

Formalization of *The homogeneous dual Ramsey theorem via Hales–Jewett with
prescribed variable density* by Jan Hubička, Matěj Konečný, Miodrag Sokić and
Stevo Todorčević.

The release development follows the short arXiv manuscript
[`equipartitions-arxiv.tex`](https://github.com/janhubicka/equipartitions/blob/77767e77cc07c6202c5f61089f343e197d7b4c74/equipartitions-arxiv.tex)
and its corresponding version-0 source. See the [statement crosswalk](docs/wiki/Formalised-statements.md)
for exact coverage.

- **Theorem 1:** [prescribedDensity](Equipartitions/HalesJewett/PrescribedDensity.lean)
  proves the full statement, including the prefix, exact rational variable
  density, orbitwise monochromaticity, and equal formal-variable and constant
  frequencies, without a faithful or transitive action assumption.
- **Fact 1:** [finiteDualRamsey](Equipartitions/Dual.lean) proves ordinary finite
  dual Ramsey using mathlib's ordinary Hales–Jewett theorem.
- **Partite lemma:** [partiteFin](Equipartitions/Partite.lean) follows the
  full-block residue argument in the manuscript. It uses density
  `(m+1)/(m+2)`, vector colours, constant residues modulo the variable-block
  count, padding, and the lift through a right inverse of the prefix map.
- **Theorem 2:** [homogeneousCoarsenings](Equipartitions/Homogeneous.lean)
  proves the homogeneous dual Ramsey theorem by the printed partite
  construction (ordinary dual Ramsey, one partite lemma, balanced extensions).
  Rigid maps represent partitions numbered by first occurrence.
- **Dyadic obstruction:** [witness_divisible](Equipartitions/Obstruction.lean)
  proves the divisibility-by-three obstruction for four and eight classes
  with three colours. The finite multiplicities are checked by kernel
  reduction; sorting triples by position or class label gives the counting
  bijection.

All of these statements are unconditional. See [validation](validation/README.md)
for the fresh build, expanded statement checks, transitive axiom inventory and
kernel replay. The only permitted axioms are the standard mathlib axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Build and verify

Lean 4.35.0-rc3; mathlib pinned in `lakefile.toml` and its dependency
revisions in `lake-manifest.json`. With Elan installed:

```sh
lake exe cache get
lake build
bash scripts/verify_local.sh
```

Import `Equipartitions` for the whole manuscript-facing development.

## Follow-up work

The already checked uniform primitive-recursive bounds, weighted profiles,
weighted fusion, character-frequency extensions and associated certificates
are preserved on [extended-development](https://github.com/janhubicka/equipartitions-lean/tree/extended-development),
at [a7bff457](https://github.com/janhubicka/equipartitions-lean/tree/a7bff4572a70d2e5153d621d2c20b70092008370).
They are not imported by this short release. In particular the archived
quantitative estimates use the former coordinate-reading partite proof, not
the new full-block proof. The primitive-recursive bound claims are supported
by those archived existence bounds, not a replay of the exact printed length
recursion. The standard Grzegorczyk-class comparison remains outside the
formal certificate.

The final deduction about ordered dyadic measure algebras using the cited
literature is not formalized. The checked arithmetic obstruction is.

## AI assistance

The Lean development was assisted by ChatGPT. Author approval of the release,
licence and publication metadata remains separate from the mechanical checks.
