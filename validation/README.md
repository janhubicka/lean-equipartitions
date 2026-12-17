# ArXiv release validation

The starting manuscript is the short draft at
[8f4ffbb](https://github.com/janhubicka/equipartitions/tree/8f4ffbb21eb2525279f93204d0c94b5dcd2fa07e).
This library-engineering revision keeps its mathematical proofs and
conclusions intact. It separates the general partition and word API from
the Ramsey arguments, generalizes the universes of the ordinary dual and
partite theorems, and adds tested mathlib interoperability and a finite
color-type version of prescribed-density Hales–Jewett.

- `source-sha256sums.txt` identifies all 21 production Lean files,
  toolchain/dependency pins, validation scripts and downstream Lean examples.
- `source.log` records source hygiene, import graph and layer checks.
  The nine dependency trees match the locked remote commits, as previously
  verified from archives; index/worktree identity was rechecked this session.
- `build.log` records a successful build of the new project checkout with
  Lean 4.35.0-rc3, with warnings treated as errors.
- `statements.log` records independent expanded statements of the two main
  theorems and partite lemma, named proof stages and their axiom dependencies.
- `clients.log` records the successful elaboration of three narrow-import
  consumer examples.
- `downstream-build.log` records a separate Lake package build of those
  examples, with the project as a path dependency.
- `project-axioms.tsv` enumerates 403 accessible declarations, with 144
  unavailable for direct enumeration; the only axioms used were
  `propext`, `Classical.choice`, and `Quot.sound`.
- `kernel-replay.log` and `module-replay.log` record the root and component
  kernel replay. Lean's own kernel is used, not an independent kernel.

The local build used path overrides to the pinned dependency source archives
instead of Git checkouts of their commits. The committed dependency manifest
retains the actual Git revisions. The ordinary Git checkout verification
command, also used in CI, is `bash scripts/verify_local.sh`.

## Mathematical boundaries

- The witness length in Theorem 1 is chosen before the coloring and prefix.
  Group names are formal, including for nonfaithful actions. The proof
  ensures equal counts of all formal variables and constant letters.
- The full-block residue partite proof is unchanged mathematically. Its
  conclusion has the exact fibre sizes and fixes the initial segment.
- The homogeneous theorem covers all rigid coarsenings. The one-class case
  is handled separately, and the ordinary dual Ramsey theorem is proved
  from mathlib's Hales–Jewett theorem.
- The dyadic obstruction uses 60 distinct pairings and kernel-reduced
  finite multiplicities; the later measure-algebra application by citation
  is outside the formal checks.
- Mathlib's `Finpartition.IsEquipartition` permits sizes differing by one.
  The new equivalence to exact uniformity requires surjectivity and
  divisibility. The new `Combinatorics.Line` and `Subspace` adapters require
  that every ordinary variable direction actually occurs.
- The earlier quantitative and weighted-profile developments remain
  separate; the printed quantitative recursion is not part of this release.

The archived earlier proof and validation remain accessible at
[6b7ee93](https://github.com/janhubicka/lean-equipartitions/tree/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78).
The manuscript links pin the exact checked source commit.
