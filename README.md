# Equipartitions — Lean companion

Formalization of *The homogeneous dual Ramsey theorem via Hales–Jewett with
prescribed variable density* by Jan Hubička, Matěj Konečný, Miodrag Sokić and
Stevo Todorčević.

The release development follows the short arXiv manuscript
[`equipartitions-arxiv.tex`](https://github.com/janhubicka/equipartitions/blob/8f4ffbb21eb2525279f93204d0c94b5dcd2fa07e/equipartitions-arxiv.tex)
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

Import `Equipartitions` for the whole development, or use narrow imports:

| Module | Reusable declarations |
|---|---|
| `Equipartitions.Words.Basic` | `Word`, `IndexedVariableWord`, evaluation and density |
| `Equipartitions.Words.Mathlib` | conversions to/from `Combinatorics.Line` and `Combinatorics.Subspace` |
| `Equipartitions.HalesJewett.PrescribedDensity` | `prescribedDensity`, `prescribedDensity_finite_colors`, insensitivity calculus |
| `Equipartitions.Partitions.Rigid` | `Rigid`, composition and kernel factorization |
| `Equipartitions.Partitions.Uniform` | `Uniform`, fibre size and scaling |
| `Equipartitions.Partitions.Mathlib` | `classMapPartition`, `uniform_iff_isEquipartition` |
| `Equipartitions.Dual` | `finiteDualRamsey` (independent of the generalized Hales–Jewett theorem) |
| `Equipartitions.Partite` | `partite`, `partiteFin` |
| `Equipartitions.Homogeneous` | `homogeneous`, `homogeneousCoarsenings` |

For example, the natural action of the symmetric group is directly usable:

```lean
import Equipartitions.HalesJewett.PrescribedDensity
open Equipartitions
example : PrescribedDensity (Equiv.Perm (Fin 2)) (Fin 2) :=
  prescribedDensity _ _
```

A separate [downstream Lake package](examples/downstream/README.md) provides
more executable examples. The package name in Lake is
`lean-equipartitions` and the Lean namespace is `Equipartitions`.
Both the partite and dual Ramsey interfaces are universe-polymorphic.
See the [API guide](docs/wiki/Using-the-library.md) for precise import and
usage instructions.

CI builds with warnings treated as errors, checks the expanded statements
and client examples, and performs the source and axiom audits and kernel
replay.

## Follow-up work

The already checked uniform primitive-recursive bounds, weighted profiles,
weighted fusion, character-frequency extensions and associated certificates
are preserved on [extended-development](https://github.com/janhubicka/lean-equipartitions/tree/extended-development),
at [a7bff457](https://github.com/janhubicka/lean-equipartitions/tree/a7bff4572a70d2e5153d621d2c20b70092008370).
They are not imported by this short release. In particular the archived
quantitative estimates use the former coordinate-reading partite proof, not
the new full-block proof. The primitive-recursive bound claims are supported
by those archived existence bounds, not a replay of the exact printed length
recursion. The standard Grzegorczyk-class comparison remains outside the
formal certificate.

The final deduction about ordered dyadic measure algebras using the cited
literature is not formalized. The checked arithmetic obstruction is.

## AI assistance

The Lean development was carried out with extensive assistance from OpenAI's
ChatGPT, including the representation choices, definitions, proofs, auxiliary
lemmas, validation scripts and documentation. The evidence is the checked Lean
code and [validation reports](validation), not a language-model
assertion. The manuscript has its own AI-assistance statement.

The project-owned Lean code and verification scripts are licensed under
[Apache-2.0](LICENSE), as in [lean-BANANA](https://github.com/janhubicka/lean-BANANA).
Dependencies retain their respective licences. The manuscript has a separate
publication licence.

## Documentation

See the [GitHub Wiki](https://github.com/janhubicka/lean-equipartitions/wiki) or its
[source pages](docs/wiki/README.md), including the exact statement crosswalk,
proof architecture, verification limits, and AI disclosure and licence.
The verification log and source hashes identify the checked development.
The manuscript pins the exact checked commit. The earlier checked proof
revision [`6b7ee93`](https://github.com/janhubicka/lean-equipartitions/commit/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78) is preserved in history.
