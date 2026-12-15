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
