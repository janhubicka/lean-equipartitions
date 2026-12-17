/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Finite words with named variables

The names of the variables need not be injectively interpreted. We use
arbitrary finite position types for block constructions, and `Fin n` for
the ordered words appearing in the theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Equipartitions

universe u v w t s

/-- A word on an alphabet with an ordered finite interval of positions. -/
abbrev Word (A : Type u) (n : ℕ) := Fin n → A
/-- A word on arbitrary positions whose entries are constants or named variables. -/
abbrev IndexedVariableWord (A : Type u) (F : Type v) (I : Type w) := I → A ⊕ F
/-- A named-variable word on an initial segment of the natural numbers. -/
abbrev VariableWord (A : Type u) (F : Type v) (n : ℕ) := IndexedVariableWord A F (Fin n)

/-- Cardinality of a predicate's satisfying positions. -/
noncomputable def count {I : Type u} (p : I → Prop) : ℕ := Nat.card {i : I // p i}

namespace count

variable {I : Type u} {J : Type v}

theorem congr (e : I ≃ J) {p : I → Prop} {q : J → Prop}
    (h : ∀ i, p i ↔ q (e i)) : count p = count q :=
  Nat.card_congr (Equiv.subtypeEquiv e h)

theorem eq_of_iff {p q : I → Prop} (h : ∀ i, p i ↔ q i) : count p = count q :=
  congr (Equiv.refl I) h

@[simp] theorem true_count : count (fun _ : I => True) = Nat.card I := Nat.card_subtype_true

@[simp] theorem false_count : count (fun _ : I => False) = 0 := by
  unfold count
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => x.property⟩)

theorem compl [Finite I] (p : I → Prop) : count p + count (fun i => ¬ p i) = Nat.card I := by
  classical
  simpa only [count, Nat.card_sum] using Nat.card_congr (Equiv.sumCompl p)

theorem le_card [Finite I] (p : I → Prop) : count p ≤ Nat.card I := by
  have h := compl p
  omega

theorem prod [Fintype I] [Finite J] (p : I × J → Prop) :
    count p = ∑ i : I, count (fun j : J => p (i, j)) := by
  unfold count
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun i j => p (i,j))), Nat.card_sigma]

theorem sum [Finite I] [Finite J] (p : I ⊕ J → Prop) :
    count p = count (fun i : I => p (.inl i)) + count (fun j : J => p (.inr j)) := by
  classical
  let e : {i : I ⊕ J // p i} ≃ {i : I // p (.inl i)} ⊕ {j : J // p (.inr j)} :=
    { toFun := fun ⟨i, h⟩ => match i with
        | .inl i => .inl ⟨i, h⟩
        | .inr j => .inr ⟨j, h⟩
      invFun := fun i => i.elim (fun x => ⟨.inl x.val, x.property⟩) (fun x => ⟨.inr x.val, x.property⟩)
      left_inv := by rintro ⟨i, h⟩; cases i <;> rfl
      right_inv := by intro i; cases i <;> rfl }
  simpa only [count, Nat.card_sum] using Nat.card_congr e

theorem const_prod [Fintype I] [Finite J] (p : I → Prop) :
    count (fun ij : I × J => p ij.1) = count p * Nat.card J := by
  classical
  let e : {ij : I × J // p ij.1} ≃ {i : I // p i} × J :=
    { toFun := fun x => (⟨x.val.1, x.property⟩, x.val.2)
      invFun := fun x => ⟨(x.1.val, x.2), x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Nat.card_prod] using Nat.card_congr e

theorem prod_const [Finite I] [Fintype J] (p : J → Prop) :
    count (fun ij : I × J => p ij.2) = Nat.card I * count p := by
  rw [← mul_comm, ← const_prod (I := J) (J := I) p]
  exact congr (Equiv.prodComm I J) fun _ => Iff.rfl

/-- Weighted counting, with a constant summand on a predicate. -/
theorem sum_ite [Fintype I] (p : I → Prop) [DecidablePred p] (a b : ℚ) :
    (∑ i : I, if p i then a else b) = (count p : ℚ) * a + (count (fun i => ¬ p i) : ℚ) * b := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := p)]
  classical
  rw [Finset.sum_congr rfl (fun i hi => ite_eq_left ((Finset.mem_filter.mp hi).2)),
    Finset.sum_congr rfl (fun i hi => ite_eq_right ((Finset.mem_filter.mp hi).2)),
    Finset.sum_const, Finset.sum_const]
  simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype, nsmul_eq_mul]

end count

namespace VariableWord

variable {A : Type u} {F : Type v} {X : Type w} {I : Type t} {J : Type s}

/-- Evaluate each variable according to its name and the input value. -/
def eval (family : F → X → A) (v : IndexedVariableWord A F I) (x : X) : I → A :=
  fun i => Sum.elim id (fun f => family f x) (v i)

/-- Variables are counted by the sum tag, independently of interpretation. -/
def isVariable (a : A ⊕ F) : Prop := match a with
  | .inl _ => False
  | .inr _ => True

instance (a : A ⊕ F) : Decidable (isVariable a) := by
  cases a
  · exact isFalse id
  · exact isTrue trivial

@[simp] theorem isVariable_inl (a : A) : ¬isVariable (Sum.inl a : A ⊕ F) := id
@[simp] theorem isVariable_inr (f : F) : isVariable (Sum.inr f : A ⊕ F) := trivial

/-- The number of positions occupied by the specified formal symbol. -/
noncomputable def symbolCount (v : IndexedVariableWord A F I) (a : A ⊕ F) : ℕ :=
  count (fun i => v i = a)

/-- The number of formal variable positions, regardless of their evaluation maps. -/
noncomputable def variableCount (v : IndexedVariableWord A F I) : ℕ :=
  count (fun i => isVariable (v i))

/-- The rational fraction of formal variable positions. For empty words it is zero. -/
noncomputable def density (v : IndexedVariableWord A F I) : ℚ :=
  (variableCount v : ℚ) / (Nat.card I : ℚ)

/-- Use a multiplicative equality to avoid repeated rational divisions. -/
theorem density_eq_iff [Finite I] [Nonempty I] (v : IndexedVariableWord A F I) (ε : ℚ) :
    density v = ε ↔ (variableCount v : ℚ) = ε * Nat.card I := by
  have h : (Nat.card I : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact div_eq_iff h

theorem density_nonneg (v : IndexedVariableWord A F I) : 0 ≤ density v := by
  unfold density
  positivity

theorem density_le_one [Finite I] (v : IndexedVariableWord A F I) : density v ≤ 1 := by
  unfold density
  by_cases h : Nat.card I = 0
  · simp [h]
  have hpos : (0 : ℚ) < Nat.card I := by exact_mod_cast Nat.pos_of_ne_zero h
  apply (div_le_iff₀ hpos).2
  simpa only [one_mul, Nat.cast_le, variableCount] using count.le_card (fun i => isVariable (v i))

@[simp] theorem eval_reindex (family : F → X → A) (v : IndexedVariableWord A F I)
    (e : J → I) (x : X) : eval family (v ∘ e) x = eval family v x ∘ e := rfl

theorem symbolCount_reindex (v : IndexedVariableWord A F I) (e : J ≃ I) (a : A ⊕ F) :
    symbolCount (v ∘ e) a = symbolCount v a := count.congr e (fun _ => Iff.rfl)

theorem variableCount_reindex (v : IndexedVariableWord A F I) (e : J ≃ I) :
    variableCount (v ∘ e) = variableCount v := count.congr e (fun _ => Iff.rfl)

theorem density_reindex (v : IndexedVariableWord A F I) (e : J ≃ I) :
    density (v ∘ e) = density v := by
  unfold density
  rw [variableCount_reindex, Nat.card_congr e]

theorem density_repeat_left [Fintype I] [Finite J] [Nonempty J]
    (v : IndexedVariableWord A F I) : density (fun ij : I × J => v ij.1) = density v := by
  unfold density variableCount
  rw [count.const_prod (fun i => isVariable (v i)), Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
  have h : (Nat.card J : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact mul_div_mul_right _ _ h

theorem density_repeat_right [Finite I] [Nonempty I] [Fintype J]
    (v : IndexedVariableWord A F J) : density (fun ij : I × J => v ij.2) = density v := by
  unfold density variableCount
  rw [count.prod_const (fun i => isVariable (v i)), Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
  have h : (Nat.card I : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact mul_div_mul_left _ _ h

variable {n : ℕ}

/-- The prescribed prefix consists entirely of constant letters. -/
def HasPrefix {k : ℕ} (v : VariableWord A F n) (z : Word A k) : Prop :=
  ∃ hk : k ≤ n, ∀ i : Fin k, v (Fin.castLE hk i) = Sum.inl (z i)

end VariableWord
end Equipartitions
