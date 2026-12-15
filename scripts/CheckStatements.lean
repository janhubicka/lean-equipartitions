import Equipartitions

open Equipartitions
open Equipartitions.VariableWord
open scoped Classical

-- This independent statement is deliberately not an alias for the library
-- contract: the following elaboration checks all quantifiers and both counts.
example (G : Type*) (A : Type*) [Group G] [MulAction G A] [Fintype G]
    [Fintype A] [Nonempty A] (α : ℚ) (ha : 0 < α) (hb : α < 1)
    (ℓ k : ℕ) (hℓ : 0 < ℓ) :
    ∃ N : ℕ, k < N ∧ ∀ (c : (Fin N → A) → Fin ℓ) (z : Fin k → A),
      ∃ v : Fin N → A ⊕ G,
        (∃ h : k ≤ N, ∀ i : Fin k, v (Fin.castLE h i) = Sum.inl (z i)) ∧
        density v = α ∧
        (∀ x y : A, (∃ g : G, g • y = x) →
          c (eval (fun g x => g • x) v x) = c (eval (fun g x => g • x) v y)) ∧
        (∀ g : G, (symbolCount v (.inr g) : ℚ) = α * N / Fintype.card G) ∧
        (∀ a : A,
          (symbolCount v (.inl a) : ℚ) = (1 - α) * N / Fintype.card A) :=
  prescribedDensity G A α ha hb ℓ k hℓ

-- Statement-level comparison of the indexed counting definitions and the
-- elementary filter counts used in the original manuscript and scaffold.
example {A F : Type*} {n : ℕ} (v : VariableWord A F n) (a : A ⊕ F) :
    symbolCount v a = (Finset.univ.filter (fun i => v i = a)).card := by
  classical
  simp [symbolCount, count, Nat.card_eq_fintype_card, Fintype.card_subtype]

example {A F : Type*} {n : ℕ} (v : VariableWord A F n) :
    variableCount v = (Finset.univ.filter (fun i => ∃ f : F, v i = Sum.inr f)).card := by
  classical
  have h (i : Fin n) : isVariable (v i) ↔ ∃ f : F, v i = Sum.inr f := by
    cases v i <;> simp [isVariable]
  unfold variableCount
  rw [count.eq_of_iff h]
  simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype]

#print axioms Equipartitions.OneWordInsensitive.insensitive
#print axioms Equipartitions.two_element_regular
#print axioms Equipartitions.Insensitive.compose_quotient
#print axioms Equipartitions.Insensitive.join
#print axioms Equipartitions.insensitive_finset_sup
#print axioms Equipartitions.Insensitive.transfer
#print axioms Equipartitions.Insensitive.product
#print axioms Equipartitions.involution_insensitive
#print axioms Equipartitions.rearrangementProjections_good
#print axioms Equipartitions.symmetric_good
#print axioms Equipartitions.regular_good
#print axioms Equipartitions.Insensitive.amplify
#print axioms Equipartitions.Insensitive.orbit_density_gt
#print axioms Equipartitions.prescribedDensity

#print Equipartitions.FiniteDualRamsey
#check Equipartitions.partiteFin
#check Equipartitions.profileCoarsenings
#check Equipartitions.homogeneous
#check Equipartitions.twoProfiles
#print axioms Equipartitions.partiteFin
#print axioms Equipartitions.Rigid.factor
#print axioms Equipartitions.profileCoarsenings
#print axioms Equipartitions.homogeneous
#print axioms Equipartitions.twoProfiles
#print axioms Equipartitions.finiteDualRamsey

#check Equipartitions.prescribedRationalCharacterDensity
#check Equipartitions.weightedProfileCoarsenings
#check Equipartitions.weightedWords
#print axioms Equipartitions.prescribedCharacterDensity
#print axioms Equipartitions.prescribedRationalCharacterDensity
#print axioms Equipartitions.weightedProfiles
#print axioms Equipartitions.weightedProfileCoarsenings
#print axioms Equipartitions.weightedFusion
#print axioms Equipartitions.weightedWords

-- Single-tail weighted proof and quantitative witness reductions.
#check Equipartitions.tailStabilization_at
#check Equipartitions.finiteDualFusion
#check Equipartitions.weightedProfiles_at
#check Equipartitions.weightedProfiles_from_density
#check Equipartitions.homogeneous_via_weighted
#check Equipartitions.profileCoarsenings_via_weighted
#check Equipartitions.twoProfiles_via_weighted
#check Equipartitions.binary_at
#check Equipartitions.prescribed_at_exact
#check Equipartitions.products_step
#check Equipartitions.products_bounded
#check Equipartitions.binary_products_bounded
#check Equipartitions.primrec_binary_product_bound
#check Equipartitions.quantitative_orbit_density
#check Equipartitions.profile_palette_card
#check Equipartitions.tail_palette_card
#check Equipartitions.primrec_padding_length
#check Equipartitions.primrec_tail_colors
#check Equipartitions.primrec_amplification_steps
#check Equipartitions.primrec_budget_iteration
#print axioms Equipartitions.tailStabilization_at
#print axioms Equipartitions.finiteDualFusion
#print axioms Equipartitions.homogeneous_via_weighted
#print axioms Equipartitions.profileCoarsenings_via_weighted
#print axioms Equipartitions.twoProfiles_via_weighted
#print axioms Equipartitions.weightedProfiles_from_density
#print axioms Equipartitions.binary_at
#print axioms Equipartitions.prescribed_at_exact
#print axioms Equipartitions.products_bounded
#print axioms Equipartitions.binary_products_bounded
#print axioms Equipartitions.primrec_binary_product_bound
#print axioms Equipartitions.quantitative_orbit_density
#print axioms Equipartitions.primrec_padding_length
#print axioms Equipartitions.primrec_tail_colors
#print axioms Equipartitions.primrec_amplification_steps
#print axioms Equipartitions.primrec_budget_iteration

-- Tagged exact-length witnesses and the fixed-action quantitative theorem.
#check Equipartitions.TaggedBound
#check Equipartitions.TaggedBound.compose
#check Equipartitions.TaggedBound.amplify_iterate
#check Equipartitions.TaggedBound.transfer
#check Equipartitions.regular_primrec_tagged_bound
#check Equipartitions.primrec_fixedActionBudget
#check Equipartitions.prescribedDensity_fixedAction_primrec
#print axioms Equipartitions.TaggedBound.compose
#print axioms Equipartitions.TaggedBound.amplify_iterate
#print axioms Equipartitions.TaggedBound.transfer
#print axioms Equipartitions.regular_primrec_tagged_bound
#print axioms Equipartitions.primrec_fixedActionBudget
#print axioms Equipartitions.prescribedDensity_fixedAction_primrec

-- Uniform cardinality-dependent length certificates.
#check Equipartitions.RankedExpr
#check Equipartitions.RankedExpr.bounded
#check Equipartitions.ranked_coordinate_and_symmetric
#check Equipartitions.regular_uniform_primrec
#check Equipartitions.primrec_uniformActionBudget
#check Equipartitions.prescribedDensity_uniform_bounded
#check Equipartitions.layer_uniformActionBudget
#print axioms Equipartitions.ranked_regular_good
#print axioms Equipartitions.regular_uniform_primrec
#print axioms Equipartitions.primrec_uniformActionBudget
#print axioms Equipartitions.prescribedDensity_uniform_bounded
#print axioms Equipartitions.layer_uniformActionBudget

-- Uniform bounds for ordinary Hales–Jewett and finite Ramsey.
#check Equipartitions.classicalHJ_bounded
#print axioms Equipartitions.classicalHJ_bounded
#print axioms Equipartitions.primrec_classicalHJBudget
#print axioms Equipartitions.layer_classicalHJBudget
#check Equipartitions.finiteRamsey_bounded
#print axioms Equipartitions.finiteRamsey_bounded
#print axioms Equipartitions.layer_ramseyBudget

-- Shelah-style first-occurrence fusion, with actual rigid witnesses.
#check Equipartitions.Dual.firsts_canonical
#print axioms Equipartitions.Dual.firsts_canonical
#print axioms Equipartitions.Dual.signature_sameFirsts
#check Equipartitions.Dual.dualRamsey_bounded
#print axioms Equipartitions.Dual.dualRamsey_bounded
#print axioms Equipartitions.Dual.primrec_dualBudget
#print axioms Equipartitions.Dual.layer_dualBudget

-- Explicit numerical functions and all of the partition conclusions.
#check Equipartitions.weightedProfiles_bounded
#print axioms Equipartitions.weightedProfiles_bounded
#print axioms Equipartitions.primrec_weightedBudget
#print axioms Equipartitions.layer_weightedBudget
#check Equipartitions.profileCoarsenings_bounded
#check Equipartitions.homogeneous_bounded
#check Equipartitions.twoProfiles_bounded
#print axioms Equipartitions.profileCoarsenings_bounded
#print axioms Equipartitions.homogeneous_bounded
#print axioms Equipartitions.twoProfiles_bounded
#print axioms Equipartitions.primrec_partitionBudget
#print axioms Equipartitions.layer_partitionBudget

example (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, m < n ∧ m ∣ n ∧ n ≤ partitionBudget k m (Fintype.card C) ∧
      ∀ χ : (Fin n → Fin k) → C, ∃ P : Fin n → Fin m, Rigid P ∧ Uniform P ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          Uniform (f ∘ P) → Uniform (g ∘ P) → χ (f ∘ P) = χ (g ∘ P) :=
  homogeneous_bounded k m hk hm hkm C
