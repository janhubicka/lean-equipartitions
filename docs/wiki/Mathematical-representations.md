# Mathematical representations

The library is independent of the partition application and based directly on mathlib:

- Finite words are `Fin n → A`. Internal blocks may be indexed by any finite type; reindexing is by an `Equiv`.
- Named variables are `A ⊕ F`, interpreted by `F → X → A`. Distinct formal names remain distinct even when their interpretations coincide.
- Counts are cardinalities of finite subtypes (`Nat.card`), with exact `ℚ` density. The statement audit identifies them with the ordinary `Finset.univ.filter` counts on `Fin n`.
- Equivalence relations and quotients are `Setoid` and `Quotient`, with mathlib's relation lattice. `Function.FactorsThrough` provides the alphabet factorization.
- All groups, homomorphisms, actions and permutations are mathlib's `Group`, `MonoidHom`, `MulEquiv`, `MulAction`, `MulAction.orbitRel`, `MulAction.IsPretransitive` and `Equiv.Perm`. No custom group implementation or faithfulness hypothesis is used. `wordAction` is the usual left coordinate action, using the inverse permutation. `optionPermHom` is a homomorphism between existing mathlib permutation groups. The Boolean exchange is merely a pair of named maps, not a replacement group type.
- Rearrangement classes are finite subtypes of words with the same content; the coordinate projection has codomain `Set.range u`.
- The Hales–Jewett theorem is universe-polymorphic. The nested finite-length/alphabet induction is implemented on small types and transported to arbitrary universes using `Fintype.equivFin`.

Use mathlib `FirstOrder.Language`, structures, embeddings and substructures when a later application requires model theory. The current group-action theorem involves no first-order structures, so a model-theoretic encoding here would only introduce an unnecessary representation layer.

Imports are restricted to the needed cardinality, finite-type, group-action, order and tactic modules, rather than the omnibus `Mathlib` import. The proof of finite dual Ramsey uses mathlib’s combinatorial lines. The partition reduction applies this proved result.
