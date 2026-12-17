# ArXiv release validation — 17 December 2026

Manuscript basis: [77767e77](https://github.com/janhubicka/equipartitions/tree/77767e77cc07c6202c5f61089f343e197d7b4c74),
the latest Overleaf-synced revision at the start of this audit. The short
manuscript is `equipartitions-arxiv.tex`. The updated manuscript links
pin this precise Lean source revision.

- `source-sha256sums.txt`: hashes of all 17 production Lean files, pins and audit scripts.
- `source.log`: all modules reachable; no forbidden proof tokens. Each extracted
  dependency archive's Git tree hash was recomputed and compared with the
  tree of the locked commit retrieved from GitHub. All nine matched.
- `build.log`: final successful incremental Lake build with pinned Lean
  4.35.0-rc3 and mathlib cache; the preceding incremental build rebuilt the
  product, extension, Hales–Jewett, partite and homogeneous modules.
- `statements.log`: successful independent expanded statement elaborations
  and named transitive axiom checks. The partite and homogeneous statements
  explicitly require fibre sizes, with the latter quantifying over all rigid
  coarsenings. Theorem 1 explicitly includes both formal and constant counts.
- `project-axioms.tsv`: 372 accessible declarations audited, 132 unavailable
  for direct enumeration. Only `propext`, `Classical.choice`, and `Quot.sound`
  were reported.
- `kernel-replay.log`: successful fresh replay of the root.
- `module-replay.log`: successful sequential replay of all 16 component
  modules, including their private data (transcribed from the successful
  command output).

The local audit used Lake package path overrides pointing to the verified
source archives instead of Git checkouts. The committed manifest is unchanged.
Source hygiene ran with `--source-only` because pin checks were performed by
the separate archive tree comparison. Normal Git checkouts should use
`bash scripts/verify_local.sh` (which checks pins as well). Replay uses
Lean's own kernel, not an independent kernel implementation.

## Adversarial review

- The witness length in Theorem 1 is chosen before both coloring and prefix.
  Group labels are formal, even if actions are not faithful.
- The full-block partite construction chooses its length before the coloring;
  its variable-block count is determined by the prescribed density. The
  residues therefore recover the actual constant content for every
  evaluation. The padding has positive counts and fixes the original
  initial segment. The zero-tail case is handled separately.
- Theorem 2 requires (N>m) and a multiple of (m). The one-class case is
  explicit. Each coarsening is covered by rigid factorization, not a selected
  family of mergers. The exact quotient fibre size follows from uniformity.
- The dyadic obstruction uses 60 distinct pairings. The finite multiplicity
  calculation is proved by kernel reduction (not native evaluation); the
  three-late-class count is a bijection of sorted triples.
- The printed qualitative theorems do not depend on weighted fusion,
  quantitative estimates or assumptions asserting their conclusions.
- The concluding primitive-recursive existence bounds are certified on the
  archived development, not as the exact length recursion of the updated
  partite proof. The measure-algebra application by citation and the
  hierarchy comparison are outside this release's formal checks.

The statements and proof correspondence were audited; author approval
and publication remain separate.
