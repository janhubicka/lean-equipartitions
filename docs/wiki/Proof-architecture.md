# Proof architecture

The formalisation follows the short manuscript. All the source links below
refer to the checked revision [current checked development](https://github.com/janhubicka/lean-equipartitions/tree/main).

1. [Words and frequencies](https://github.com/janhubicka/lean-equipartitions/tree/main/Equipartitions/Words):
   words, evaluation, content, rearrangements and block counts.
2. [Products](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/HalesJewett/Products.lean),
   [involutions](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/HalesJewett/Involution.lean)
   and [composition](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/HalesJewett/Composition.lean):
   insensitivity for families of maps.
3. [Actions](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/HalesJewett/Actions.lean)
   and [positive density](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/HalesJewett/Positive.lean):
   joins, transfer, products and simultaneous induction for coordinate
   projections and symmetric groups.
4. [Amplification](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/HalesJewett/Amplification.lean)
   and [prescribed density](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/HalesJewett/PrescribedDensity.lean):
   density tending to one, symmetrisation, prescribed prefix and exact counts.
5. [Ordinary finite dual Ramsey](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Dual.lean):
   class maps and the reduction to mathlib's ordinary Hales–Jewett theorem.
   The [rigid map module](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Partitions/Rigid.lean)
   and [uniform map module](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Partitions/Uniform.lean)
   isolate general class-map facts. Ordinary dual Ramsey is independent of
   all prescribed-density and partite modules.
6. [Partite lemma](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Partite.lean)
   and [homogeneous dual Ramsey](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Homogeneous.lean):
   residue-and-padding proof, followed by balanced extensions and the
   ordinary dual Ramsey theorem.
7. [Dyadic obstruction](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Obstruction.lean):
   triple colourings, the 60 pairings and divisibility by three.

The quantitative and weighted extensions live in the archived development,
not in the import graph of the short manuscript.

The optional interoperability modules
[`Words.Mathlib`](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Words/Mathlib.lean)
and
[`Partitions.Mathlib`](https://github.com/janhubicka/lean-equipartitions/blob/main/Equipartitions/Partitions/Mathlib.lean)
connect the paper's representations to mathlib without making the core
proofs depend on those adapters.
