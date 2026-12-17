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

-- Section 3: check named proof stages and their transitive axioms.
#print axioms Equipartitions.OneWordInsensitive.insensitive
#print axioms Equipartitions.products_colors_on
#print axioms Equipartitions.Insensitive.extend_on
#print axioms Equipartitions.two_element_regular
#print axioms Equipartitions.Insensitive.relabel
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

-- Section 4: independent statement of the partite lemma in the paper's
-- finite-ordinal representation; the fibre-size equality is explicit.
example (k d n ℓ : ℕ) (hk : 0 < k) (hkd : k ≤ d) (hdn : d ≤ n) (hℓ : 0 < ℓ) :
    ∃ N : ℕ, ∃ hN : d ≤ N, n ∣ N ∧
      ∀ χ : (Fin N → Fin k) → Fin ℓ,
        ∃ π : Fin N → Fin n, Function.Surjective π ∧
          (∀ i, π (Fin.castLE hN i) = Fin.castLE hdn i) ∧
          (∀ i, content π i = N/n) ∧
          ∀ x y : Fin n → Fin k, content x = content y →
            x ∘ Fin.castLE hdn = y ∘ Fin.castLE hdn →
            Function.Surjective (x ∘ Fin.castLE hdn) →
            χ (x ∘ π) = χ (y ∘ π) := by
  let : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  have hd := hk.trans_le hkd
  obtain ⟨N,hN,hdvd,H⟩ := partiteFin hd hdn (Fin k) (Fin ℓ)
  refine ⟨N,hN,hdvd,fun χ => ?_⟩
  obtain ⟨π,hU,hs,hfix,hcol⟩ := H χ
  refine ⟨π,hs,hfix,fun i => ?_,hcol⟩
  exact (Nat.mul_div_cancel_left _ (hd.trans_le hdn)).symm.trans (congrArg (· / n) (hU.size i))

-- Theorem 2: colour class maps, quantify over all coarsenings (not
-- merely designated mergers), and express homogeneity by exact counts.
example (k m ℓ : ℕ) (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m) (hℓ : 0 < ℓ) :
    ∃ N : ℕ, m < N ∧ m ∣ N ∧
      ∀ χ : (Fin N → Fin k) → Fin ℓ, ∃ E : Fin N → Fin m,
        Rigid E ∧ (∀ i, content E i = N/m) ∧
        ∀ F G : Fin N → Fin k, Rigid F → Rigid G →
          (∀ i j, E i = E j → F i = F j) →
          (∀ i j, E i = E j → G i = G j) →
          (∀ i, content F i = N/k) →
          (∀ i, content G i = N/k) → χ F = χ G := by
  let : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  obtain ⟨N,hn,hd,H⟩ := homogeneousCoarsenings k m hk hm hkm (Fin ℓ)
  refine ⟨N,hn,hd,fun χ => ?_⟩
  obtain ⟨E,hE,hU,hmono⟩ := H χ
  refine ⟨E,hE,fun i => ?_,fun F G hF hG hf hg eF eG => ?_⟩
  · exact (Nat.mul_div_cancel_left _ hm).symm.trans (congrArg (· / m) (hU.size i))
  · exact hmono F G hF hG hf hg (fun i j => (eF i).trans (eF j).symm)
      (fun i j => (eG i).trans (eG j).symm)

#print Equipartitions.FiniteDualRamsey
#print axioms Equipartitions.finiteDualRamsey
#print axioms Equipartitions.partite
#print axioms Equipartitions.partiteFin
#print axioms Equipartitions.homogeneous
#print axioms Equipartitions.homogeneousCoarsenings
#print axioms Equipartitions.Dyadic.witness_divisible
