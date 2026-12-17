/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.HalesJewett.Actions

/-! # Binary projections and involution actions -/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

/-- The two Boolean action maps, with `false` naming the identity. -/
def binaryFamily (b x : Bool) : Bool := if b then !x else x

/-- Toggle one coordinate of a Boolean tuple. -/
def toggle {I : Type*} [DecidableEq I] (i : I) : Equiv.Perm (I → Bool) where
  toFun z := Function.update z i (!z i)
  invFun z := Function.update z i (!z i)
  left_inv z := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  right_inv z := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]

/-- For two different coordinates, exactly half the binary tuples disagree.
The involution toggling the first coordinate exchanges the two sets. -/
theorem binary_disagreement {I : Type*} [Fintype I] (i j : I) (hij : i ≠ j) :
    2 * count (fun z : I → Bool => z i ≠ z j) = Nat.card (I → Bool) := by
  classical
  have h := count.congr (toggle i) (p := fun z : I → Bool => z i ≠ z j)
    (q := fun z => z i = z j) ?_
  · have hc := count.compl (fun z : I → Bool => z i ≠ z j)
    simp only [not_not] at hc
    omega
  · intro z
    change (z i ≠ z j) ↔ Function.update z i (!z i) i = Function.update z i (!z i) j
    rw [Function.update_self, Function.update_of_ne hij.symm]
    cases z i <;> cases z j <;> decide

/-- The projection proof of the involution-word lemma. The length is
`2^(ℓ+1)`, by taking all Boolean tuples as positions. -/
theorem binary_at (ℓ : ℕ) (χ : Word Bool (2^(ℓ+1)) → Fin ℓ) :
    ∃ v : VariableWord Bool Bool (2^(ℓ+1)), density v = 1/2 ∧
      ∀ x y, χ (eval binaryFamily v x) = χ (eval binaryFamily v y) := by
  classical
  let I := Fin (ℓ + 1) → Bool
  let e : I ≃ Fin (2^(ℓ+1)) := Fintype.equivOfCardEq (by simp [I])
  let χ₀ (w : I → Bool) := χ (w ∘ e.symm)
  change ∃ v : VariableWord Bool Bool (2^(ℓ+1)), _
  have claim : ∃ v : IndexedVariableWord Bool Bool I, density v = 1/2 ∧
      ∀ x y, χ₀ (eval binaryFamily v x) = χ₀ (eval binaryFamily v y) := by

    let col (i : Fin (ℓ + 1)) := χ₀ (fun z : I => z i)
    have hc : Fintype.card (Fin (ℓ + 1)) > Fintype.card (Fin ℓ) := by simp
    obtain ⟨i, j, hij, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt col hc
    let v : IndexedVariableWord Bool Bool I := fun z => if z i = z j then .inl (z i) else .inr (z i)
    have hd : variableCount v = count (fun z : I => z i ≠ z j) := by
      apply count.eq_of_iff
      intro z
      by_cases h : z i = z j <;> simp [v, h]
    have hmass := binary_disagreement i j hij
    have hhalf : (2 : ℚ) * variableCount v = Nat.card I := by
      rw [hd]; exact_mod_cast hmass
    have hev0 : eval binaryFamily v false = fun z : I => z i := by
      funext z
      cases hi : z i <;> cases hj : z j <;> simp [eval, v, binaryFamily, hi, hj]
    have hev1 : eval binaryFamily v true = fun z : I => z j := by
      funext z
      cases hi : z i <;> cases hj : z j <;> simp [eval, v, binaryFamily, hi, hj]
    refine ⟨v, (density_eq_iff _ _).2 (by linarith), fun x y => ?_⟩
    cases x <;> cases y <;> simp_all [col]
  obtain ⟨v,hv,hc⟩ := claim
  exact ⟨v ∘ e.symm, (density_reindex v e.symm).trans hv, hc⟩

/-- Binary insensitivity follows from the exact length estimate. -/
theorem binary_insensitive : Insensitive binaryFamily (⊤ : Setoid Bool) (1/2) := by
  apply OneWordInsensitive.insensitive
  refine ⟨by norm_num, by norm_num, fun ℓ _ => ⟨2^(ℓ+1), by positivity, fun χ => ?_⟩⟩
  obtain ⟨v,hv,hc⟩ := binary_at ℓ χ
  exact ⟨v,hv, fun x y _ => hc x y⟩

/-- Exact regular action version of the involution lemma: every group with
exactly two elements is insensitive at density `1/2`. -/
theorem two_element_regular (G : Type*) [Group G] [Fintype G] (hG : Fintype.card G = 2) :
    Insensitive (fun g x : G => g * x) ⊤ (1/2) := by
  classical
  let e₀ : Bool ≃ G := Fintype.equivOfCardEq (by simp [hG])
  let e : Bool ≃ G := e₀.trans (Equiv.swap (e₀ false) 1)
  have h0 : e false = 1 := by simp [e]
  have h0' : e.symm 1 = false := by rw [← h0]; simp
  have h1 : e true ≠ 1 := by
    intro h
    have hf := e.injective (h.trans h0.symm)
    contradiction
  have hsq : e true * e true = 1 := by
    obtain ⟨b, hb⟩ := e.surjective (e true * e true)
    cases b
    · exact hb.symm.trans h0
    · have he : e true * e true = 1 * e true := by simpa using hb.symm
      exact False.elim (h1 (mul_right_cancel he))
  refine (binary_insensitive.oneWord.relabel e.symm e e ?_ (fun _ _ _ => trivial)).insensitive
  intro b x
  obtain ⟨q, rfl⟩ := e.surjective x
  cases b <;> cases q <;> simp [binaryFamily, h0, h0', hsq]

/-- The orbit relation of a single involution. -/
def involutionRel {X : Type*} (s : X → X) (hs : Function.Involutive s) : Setoid X where
  r x y := x = y ∨ x = s y
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro x y h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hs y).symm, by
    intro x y z hxy hyz
    rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (hs z)⟩

def involutionFamily {X : Type*} (s : X → X) (b : Bool) (x : X) : X := if b then s x else x

/-- Every action generated by an involution is good, including fixed points. -/
theorem involution_insensitive {X : Type*} [Fintype X] (s : X → X) (hs : Function.Involutive s) :
    Insensitive (involutionFamily s) (involutionRel s hs)
      ((1/2) ^ Nat.card (Quotient (involutionRel s hs))) := by
  classical
  let R := involutionRel s hs
  apply insensitive_union (involutionFamily s) R (1/2)
    (fun b x => by cases b; exact Or.inl rfl; exact Or.inr rfl)
    binaryFamily (fun b c x => by cases b <;> cases c <;> simp [binaryFamily, involutionFamily, hs x])
  intro c
  let x₀ := Quotient.out c
  let ι : Bool → X := fun b => involutionFamily s b x₀
  apply OneWordInsensitive.insensitive
  refine binary_insensitive.oneWord.extend ι ι ?_ ?_
  · intro a b
    cases a <;> cases b <;> simp [ι, binaryFamily, involutionFamily, hs x₀]
  · intro x y hxy
    rcases (selectedRel_iff _ _ _ _).1 hxy with rfl | ⟨hxy, hx⟩
    · exact Or.inl rfl
    have hx' : Quotient.mk R x = c := Finset.mem_singleton.mp hx
    have hy' : Quotient.mk R y = c := (Quotient.sound hxy).symm.trans hx'
    have he (z : X) (hz : Quotient.mk R z = c) : ∃ b, z = ι b := by
      have h : R.r z x₀ := Quotient.exact (hz.trans (Quotient.out_eq c).symm)
      rcases h with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨a, ha⟩ := he x hx'
    obtain ⟨b, hb⟩ := he y hy'
    exact Or.inr ⟨a, b, ha, hb, trivial⟩

end Equipartitions
