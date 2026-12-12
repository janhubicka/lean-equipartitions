# Verification and proof boundaries

**Current status: not compiled or verified.** The local container in which this scaffold was created does not have Lean, Lake or Elan. DNS resolution for GitHub, raw GitHub content and Lean's release host fails. The GitHub connector can read and write the private repository, but cannot execute Lean. Do not infer verification from this scaffold or from successful checks of another manuscript.

## Local verification gate

1. Resolve the pinned toolchain and mathlib dependency, generate and commit the dependency lockfile.
2. Compile the library with `lake build`. Treat proof-hole warnings as failures; reject `sorry`, `admit`, added axioms and replacement of a proof by a proposition-valued definition.
3. For every crosswalk entry, compile a separate audit module that checks the declaration's expected statement and prints its transitive axioms. Only standard Lean classical axioms (`propext`, `Classical.choice`, `Quot.sound`) are acceptable; check that no `sorryAx` or custom assumptions occur.
4. Ensure the default aggregate imports all production proof modules. Rebuild from a clean local checkout and record exact commits, toolchain and audit outputs. For release, follow the strict replay/axiom-inventory practice of lean-BANANA.
5. Independently compare each declaration's hypotheses, quantifiers, interpretation and conclusion with the exact manuscript version. Obtain author acceptance of the correspondence.

## Manuscript validation marks

Follow the BANANA distinction between verified, interface/conditional, and partial coverage. Use pinned source links, stable declaration names and actual line ranges. Do not add a positive verification mark merely because a statement contract exists, a proof looks correct mathematically, or an older version had a successful build. In particular, there is no verified mark to add for Theorem 1 yet. Only mark results in the initial scope once their actual Lean declarations and correspondence have passed the checks above.

No GitHub Actions run is necessary during the private development; the first gate is local execution in an environment with the toolchain and dependencies. No PDF or binary build outputs belong in the source repository.
