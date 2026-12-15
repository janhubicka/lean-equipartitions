# Local validation — single-tail weighted proof and quantitative ingredients

15 December 2026; Lean 4.35.0-rc3, the same pinned mathlib tree and inherited
dependencies as the preceding validation. The nine source tree hashes were
checked again. Lake used local path overrides to those archives; its warning
is expected, and the repository's actual lockfile is unchanged.

## Qualitative proof

The weighted word theorem now follows the proof in the paper: ordinary dual
Ramsey fusion across arities, one prescribed-density Hales–Jewett application
to stabilize the tail, and weighted completion. The previous repeated
uniform-profile fusion is no longer the proof of weightedWords. The
homogeneous and prescribed-profile theorems are also checked directly as
specializations of weighted completion. For the single-arity estimate the
positive mass vector is encoded by predecessors in Fin T, so the exact
vector palette is of size ℓ^(T^k).

## Quantitative proof boundary

- Binary projection witness length 2^(ℓ+1) and a primitive-recursive binary
  product witness majorant, proved via the common-length product step.
- Exact padding length (k+1)|A|QL|G| for P/Q = α/γ.
- Amplification iteration count and reduced denominator bound, conditional
  on a reciprocal lower bound for the starting positive density. The
  orbit-density theorem uses one extra iteration to handle the empty case.
- Exact-length tail stabilization and fixed-arity weighted completion from
  ordinary dual Ramsey and prescribed-density witnesses at specified lengths.
- Primitive recursiveness of the above numerical operations, including a
  bounded number of iterations of a fixed primitive-recursive majorant.

These are mathematical witness/estimate theorems, not numerical spot checks.
They do **not** yet verify the full uniform bounds in Theorem 4: the extended
witness length recurrence through the positive-density proof and amplification
and its uniform expression-size estimate remain to be formalized. The
quantitative Graham–Rothschild bound and the Grzegorczyk hierarchy estimates
are also not formalized. Ordinary dual Ramsey itself is proved without a
bound, from mathlib's Hales–Jewett theorem.

## Checks

The complete Lake build, expanded statement checks, dependency/source audit,
and replay of all changed proof modules passed. The transitive axiom
inventory checked 385 available project declarations; 81 private constants
were not available for direct inspection. The allowed axioms are propext,
Classical.choice, and Quot.sound. See the accompanying logs and source
hashes. The kernel replay uses Lean's own kernel.

The subsequent fresh replay of the complete library closure also passed;
see kernel-replay.log. The proof source is identical to 084cfa0ff4cbff013946aa2cf5f6f87f9e857e58.
