# Mathematical representations

The library should be independent of the manuscript's partition application.

- Finite words: `Fin n → A`, with mathlib finite types, finite sums and cardinalities, not a new finite-sequence framework.
- Named variables: `A ⊕ F`, interpreted by `F → X → A`. The formal name type is separate from the interpretation. This prevents accidental collapse of the density and frequencies under relabeling.
- Equivalences and quotients: mathlib/Lean `Setoid` and `Quotient`, with the quotient map and standard relation lattice.
- Group actions: mathlib `Group`, `MulAction`, `MulAction.orbitRel`, `MulAction.IsPretransitive`, subgroups and `Equiv.Perm`. Do not assume a faithful action.
- Rearrangement classes: use mathlib's finite words/tuples, permutations and multiplicity counts. Prove the equivalence between equal multiplicities and membership in a permutation orbit once as a general auxiliary lemma.
- Density: exact rationals, supported by cardinality identities; no approximation or floating-point calculations.
- Concatenation and repetition: use finite-index equivalences for products/sums of blocks and preserve their evaluation and count identities.

Use existing mathlib model-theoretic definitions (`FirstOrder.Language`, structures, embeddings, substructures and related interfaces) when a later application actually involves them. The current group-action Hales–Jewett theorem does not require a first-order encoding: introducing one just to use model theory would add an unnecessary representation layer.

The initial word and statement files use a broad mathlib import while the interface is being tested. Narrow imports to the actual dependencies before release. No existing project-specific Ramsey theorem should be introduced as an assumption or replacement for the proof being verified.
