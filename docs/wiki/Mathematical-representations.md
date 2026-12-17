# Mathematical representations

- A word over (A) is a function `Fin n → A`.
- Formal variable symbols are the right summand of `A ⊕ F`, with a
  separate evaluation map `F → X → A`. This distinguishes formal names
  even if the maps they name coincide. Density is the rational proportion
  of positions in the right summand.
- A group uses its mathlib `MulAction`; the orbit relation is the actual
  orbit equivalence. There is no faithfulness requirement.
- A partition with (k) classes is represented by a rigid surjection
  `Fin n → Fin k` (labels ordered by first occurrence). Coarsenings
  factor through the original class map. `Rigid.factor` proves that every
  such rigid class map is a rigid merger, and `Uniform.size` connects
  equal fibre sizes to the common quotient.
- The partite proof uses the sum of the initial segment and tail labels
  internally; the output is transported back to a finite ordinal,
  preserving the initial segment pointwise.
