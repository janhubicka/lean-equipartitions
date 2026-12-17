# Proof architecture

The formalisation follows the short manuscript. All the source links below
refer to the checked revision [`6b7ee93`](https://github.com/janhubicka/lean-equipartitions/commit/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78).

1. [Words and frequencies](https://github.com/janhubicka/lean-equipartitions/tree/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/Words):
   words, evaluation, content, rearrangements and block counts.
2. [Products](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/HalesJewett/Products.lean),
   [involutions](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/HalesJewett/Involution.lean)
   and [composition](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/HalesJewett/Composition.lean):
   insensitivity for families of maps.
3. [Actions](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/HalesJewett/Actions.lean)
   and [positive density](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/HalesJewett/Positive.lean):
   joins, transfer, products and simultaneous induction for coordinate
   projections and symmetric groups.
4. [Amplification](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/HalesJewett/Amplification.lean)
   and [prescribed density](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/HalesJewett/PrescribedDensity.lean):
   density tending to one, symmetrisation, prescribed prefix and exact counts.
5. [Ordinary finite dual Ramsey](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/Dual.lean):
   class maps and the reduction to mathlib's ordinary Hales–Jewett theorem.
6. [Partite lemma](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/Partite.lean)
   and [homogeneous dual Ramsey](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/Homogeneous.lean):
   residue-and-padding proof, followed by balanced extensions and the
   ordinary dual Ramsey theorem.
7. [Dyadic obstruction](https://github.com/janhubicka/lean-equipartitions/blob/6b7ee93d5bb0028be0886b3318e1ea9322ab3a78/Equipartitions/Obstruction.lean):
   triple colourings, the 60 pairings and divisibility by three.

The quantitative and weighted extensions live in the archived development,
not in the import graph of the short manuscript.
