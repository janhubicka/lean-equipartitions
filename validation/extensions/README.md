# Supplemental local validation

The two new modules, CharacterDensity and WeightedProfiles, built successfully
together with the root library. The expanded statements and named transitive
axiom checks passed (only propext, Classical.choice and Quot.sound).
Lean's kernel replay passed for both new modules. The source hygiene check
covers every production file including the new imports. The pinned source
archives are unchanged from the comprehensive validation at a689536659398f2994b6893f2315b764be5ad90a;
the nine Git trees were rechecked. The same local path-override warning
is expected. No old mathematical proof module was changed.

The comprehensive fresh-root replay and all-declaration inventory in the
parent directory refer to that earlier commit, not a purported rerun of
the entire library here. The kernel replay of the new modules and their
axiom reports are archived in this directory.

The alternative one-tail proof in the weighted word note is mathematically
given but not separately replayed: the actual Lean proof of simultaneous
arities uses fusion of uniform profile embeddings. Direct weighted
completion for a single arity is checked.
