/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Words.Rearrangements

/-! # Frequencies, symmetrization, and balanced prefixes -/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

/-- Total variable multiplicity is the sum of the formal variable frequencies. -/
theorem sum_variable_counts {I A F : Type*} [Fintype I] [Fintype F] (w : IndexedVariableWord A F I) :
    ∑ f : F, symbolCount w (.inr f) = variableCount w := by
  classical
  simp only [symbolCount, variableCount, count_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  cases w i <;> simp [isVariable]

/-- Total constant multiplicity is the number of nonvariable positions. -/
theorem sum_constant_counts {I A F : Type*} [Fintype I] [Fintype A] (w : IndexedVariableWord A F I) :
    (∑ a : A, symbolCount w (.inl a)) + variableCount w = Nat.card I := by
  classical
  have h : (∑ a : A, symbolCount w (.inl a)) = count (fun i => ¬ isVariable (w i)) := by
    simp only [symbolCount, count_eq_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    cases w i <;> simp [isVariable]
  rw [h, add_comm]
  exact count.compl _

/-- Equal variable frequencies and the density determine each multiplicity. -/
theorem variable_frequency {I A F : Type*} [Fintype I] [Nonempty I] [Fintype F] [Nonempty F]
    (w : IndexedVariableWord A F I) (h : ∀ f g : F, symbolCount w (.inr f) = symbolCount w (.inr g))
    (f : F) : (symbolCount w (.inr f) : ℚ) = density w * Nat.card I / Fintype.card F := by
  have hm := (density_eq_iff w (density w)).1 rfl
  have hs := sum_variable_counts w
  have htotal : Fintype.card F * symbolCount w (.inr f) = variableCount w := by
    rw [← hs]
    simp [h _ f]
  have htotal' : (Fintype.card F : ℚ) * symbolCount w (.inr f) = variableCount w := by exact_mod_cast htotal
  apply (eq_div_iff (by positivity : (Fintype.card F : ℚ) ≠ 0)).2
  rw [← hm, mul_comm]
  exact htotal'

/-- Equal constant frequencies and the density determine each multiplicity. -/
theorem constant_frequency {I A F : Type*} [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
    (w : IndexedVariableWord A F I) (h : ∀ a b : A, symbolCount w (.inl a) = symbolCount w (.inl b))
    (a : A) : (symbolCount w (.inl a) : ℚ) = (1-density w) * Nat.card I / Fintype.card A := by
  have hm := (density_eq_iff w (density w)).1 rfl
  have hs := sum_constant_counts w
  have htotal : Fintype.card A * symbolCount w (.inl a) + variableCount w = Nat.card I := by
    simpa [h _ a, nsmul_eq_mul] using hs
  have htotal' : (Fintype.card A : ℚ) * symbolCount w (.inl a) + variableCount w = Nat.card I := by exact_mod_cast htotal
  apply (eq_div_iff (by positivity : (Fintype.card A : ℚ) ≠ 0)).2
  nlinarith

/-- A uniformly distributed constant word can begin with any prescribed prefix
of length at most the multiplicity allotted to each letter. -/
theorem exists_balanced_prefix {A : Type*} [Fintype A] [Nonempty A] {k b : ℕ} (hk : k ≤ b)
    (z : Word A k) : ∃ hkm : k ≤ b * Fintype.card A,
      ∃ u : Word A (b * Fintype.card A),
        (∀ i : Fin k, u (Fin.castLE hkm i) = z i) ∧ (∀ a : A, content u a = b) := by
  classical
  have hkm : k ≤ b * Fintype.card A := hk.trans (by
    have h : 1 ≤ Fintype.card A := Fintype.card_pos
    simpa using Nat.mul_le_mul_left b h)
  let e : Fin (b * Fintype.card A) ≃ A × Fin b :=
    ((Fintype.equivFin (A × Fin b)).trans (finCongr (by simp [mul_comm]))).symm
  let f (i : Fin k) := e (Fin.castLE hkm i)
  let g (i : Fin k) := (z i, Fin.castLE hk i)
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin (b * Fintype.card A) => x.val) (e.injective h))
  have hg : Function.Injective g := by
    intro i j h
    exact Fin.ext (congrArg (fun x : A × Fin b => x.2.val) h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let u : Word A (b * Fintype.card A) := Prod.fst ∘ (e.trans σ)
  refine ⟨hkm,u,fun i => congrArg Prod.fst (hσ i),fun a => ?_⟩
  change content (Prod.fst ∘ (e.trans σ)) a = b
  rw [content_reindex]
  unfold content
  rw [count.const_prod (fun a' : A => a' = a)]
  simp [count, Nat.card_eq_fintype_card]

section Symmetrization

variable {G A I : Type*} [Group G] [MulAction G A]

/-- Left multiplication/translation on the formal alphabet. -/
def actSymbol (g : G) (a : A ⊕ G) : A ⊕ G := Sum.map (g • ·) (g * ·) a

theorem actSymbol_mul (g h : G) (a : A ⊕ G) : actSymbol (g*h) a = actSymbol g (actSymbol h a) := by
  cases a <;> simp [actSymbol, mul_smul, mul_assoc]

theorem actSymbol_injective (g : G) : Function.Injective (actSymbol (A:=A) g) :=
  (Equiv.sumCongr (MulAction.toPerm g : Equiv.Perm A) (Equiv.mulLeft g)).injective

/-- Concatenate all translates of a word (using unordered positions here). -/
def symmetrize (v : IndexedVariableWord A G I) : IndexedVariableWord A G (I × G) :=
  fun ig => actSymbol ig.2 (v ig.1)

def symmetrizeEval (u : I → A) : I × G → A := fun ig => ig.2 • u ig.1

theorem eval_symmetrize (v : IndexedVariableWord A G I) (x : A) :
    eval (fun (g : G) (x : A) => g • x) (symmetrize v) x = symmetrizeEval (eval (fun (g : G) (x : A) => g • x) v x) := by
  funext ig
  cases h : v ig.1 <;> simp [symmetrize, symmetrizeEval, actSymbol, eval, h, mul_smul]

theorem density_symmetrize [Fintype I] [Finite G] (v : IndexedVariableWord A G I) :
    density (symmetrize v) = density v := by
  have h : variableCount (symmetrize v) = variableCount (fun ig : I × G => v ig.1) := by
    apply count.eq_of_iff
    intro ig
    cases h : v ig.1 <;> simp [symmetrize, actSymbol, h]
  calc
    density (symmetrize v) = density (fun ig : I × G => v ig.1) := by unfold density; rw [h]
    _ = density v := density_repeat_left v

/-- The symmetrized counts are invariant under translating the symbol. -/
theorem symmetrize_count (v : IndexedVariableWord A G I) (g : G) (a : A ⊕ G) :
    symbolCount (symmetrize v) (actSymbol g a) = symbolCount (symmetrize v) a := by
  symm
  apply count.congr ((Equiv.refl I).prodCongr (Equiv.mulLeft g))
  intro ig
  change actSymbol ig.2 (v ig.1) = a ↔ actSymbol (g * ig.2) (v ig.1) = actSymbol g a
  rw [actSymbol_mul]
  exact (actSymbol_injective g).eq_iff.symm

theorem symmetrize_variables (v : IndexedVariableWord A G I) (g h : G) :
    symbolCount (symmetrize v) (.inr g) = symbolCount (symmetrize v) (.inr h) := by
  simpa [actSymbol] using symmetrize_count v (g*h⁻¹) (Sum.inr h)

theorem symmetrize_constants [MulAction.IsPretransitive G A] (v : IndexedVariableWord A G I) (a b : A) :
    symbolCount (symmetrize v) (.inl a) = symbolCount (symmetrize v) (.inl b) := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G b a
  simpa [actSymbol,hg] using symmetrize_count v g (Sum.inl b)

end Symmetrization
end Equipartitions
