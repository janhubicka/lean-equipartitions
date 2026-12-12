# Local validation — 12 December 2026

The archived logs were produced locally with Lean 4.35.0-rc3 and the mathlib lockfile committed here. `source-sha256sums.txt` identifies the exact source, toolchain and manifest checked. The build was started with this project's local build directory removed; the pinned mathlib cache was reused.

- `source.log`: all production modules reachable and source hygiene passed; every dependency checkout matches the locked Git revision.
- `build.log`: successful clean local build, without proof-hole warnings.
- `statements.log`: a separately elaborated, expanded statement of Theorem 1, independent count-identity examples and fourteen named axiom reports.
- `project-axioms.tsv`: 211 available project declarations inspected individually using Lean's axiom collector; all dependencies belong to the three standard classical axioms. 67 module-system constants were unavailable for direct inspection in the imported environment.
- `kernel-replay.log`: successful `lake env leanchecker --fresh --verbose Equipartitions`, exit status 0.
- `module-replay.log`: all twelve component modules also passed sequential replay against their imported environments, including their private object-file parts. The parallel component-check attempt exceeded available memory; the sequential replay passed.

The fresh replay uses Lean's own kernel, not an external verifier. To reproduce the tests and the sequential per-component replay, run `bash scripts/verify_local.sh` from a checkout with the pinned toolchain and dependencies installed. No GitHub Actions or release publication is required.
