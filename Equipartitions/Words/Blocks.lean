/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Words.Basic

/-! # Counting in concatenations and substitutions -/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions.VariableWord

/-- A rectangular concatenation in which the blocks over variable outer
positions have density `a`, and the blocks over constant positions have density
`b`. This covers composition, density amplification, and block expansion. -/
theorem density_blocks {I J A B F H : Type*} [Fintype I] [Finite J]
    [Nonempty I] [Nonempty J]
    (u : IndexedVariableWord B F I) (v : I → IndexedVariableWord A H J)
    (a b : ℚ)
    (hv : ∀ i, density (v i) = if isVariable (u i) then a else b) :
    density (fun ij : I × J => v ij.1 ij.2) = density u * a + (1 - density u) * b := by
  classical
  apply (density_eq_iff _ _).2
  have hmass : ∀ i, (variableCount (v i) : ℚ) =
      (if isVariable (u i) then a else b) * Nat.card J :=
    fun i => (density_eq_iff _ _).1 (hv i)
  have hcompl := count.compl (fun i => isVariable (u i))
  have htotal : (variableCount u : ℚ) + (count (fun i => ¬ isVariable (u i)) : ℚ) = Nat.card I := by
    exact_mod_cast hcompl
  have hpos : (Nat.card I : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hcount : (variableCount (fun ij : I × J => v ij.1 ij.2) : ℚ) =
      ∑ i : I, (variableCount (v i) : ℚ) := by
    simp only [variableCount, count.prod, Nat.cast_sum]
  rw [hcount]
  simp_rw [hmass]
  rw [← Finset.sum_mul, count.sum_ite, Nat.card_prod, Nat.cast_mul]
  change ((variableCount u : ℚ) * a + (count (fun i => ¬ isVariable (u i)) : ℚ) * b) * Nat.card J = _
  rw [show (count (fun i => ¬ isVariable (u i)) : ℚ) = Nat.card I - variableCount u by linarith]
  unfold density
  field_simp

/-- Renaming formal variable symbols and constant letters preserves density. -/
theorem density_map {I A B F H : Type*}
    (u : IndexedVariableWord A F I) (a : A → B) (f : F → H) :
    density (Sum.map a f ∘ u) = density u := by
  unfold density variableCount
  have h : count (fun i => isVariable ((Sum.map a f ∘ u) i)) = count (fun i => isVariable (u i)) :=
    count.eq_of_iff (fun i => by cases h : u i <;> simp [h])
  rw [h]

/-- A block entirely of constants has zero density. -/
@[simp] theorem density_constant {I A F : Type*} (v : I → A) :
    density (fun i => (Sum.inl (v i) : A ⊕ F)) = 0 := by
  simp [density, variableCount, isVariable]

/-- A block entirely of variables has density one. -/
@[simp] theorem density_variables {I A F : Type*} [Finite I] [Nonempty I] (v : I → F) :
    density (fun i => (Sum.inr (v i) : A ⊕ F)) = 1 := by
  have h : (Nat.card I : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp [density, variableCount, isVariable, h]

end Equipartitions.VariableWord
