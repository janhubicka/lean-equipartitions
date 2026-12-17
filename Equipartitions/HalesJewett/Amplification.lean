/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.HalesJewett.Actions

/-! # Increasing the density for regular actions -/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

variable {G : Type*} [Group G]

/-- Evaluation of a single regular-action symbol. -/
def evalLetter (a : G ⊕ G) (x : G) : G := a.elim id (· * x)

/-- The manuscript's substitution `T_a`: inner variables have priority. -/
def amplifyLetter (a b : G ⊕ G) : G ⊕ G :=
  match b with
  | .inl r => Sum.map (r * ·) (r * ·) a
  | .inr r => .inr r

/-- A single substitution identity combines both cases of the manuscript's
Equation on density amplification; it uses no commutativity. -/
theorem amplifyLetter_eval (a b : G ⊕ G) (x : G) :
    evalLetter (amplifyLetter a b) x =
      evalLetter b (x * (evalLetter a x)⁻¹) * evalLetter a x := by
  cases a <;> cases b <;> simp [evalLetter, amplifyLetter, mul_assoc]

/-- Lemma `lem:match` (density amplification). -/
theorem Insensitive.amplify [Fintype G] {ε β : ℚ}
    (inner : Insensitive (fun g x : G => g * x) ⊤ ε)
    (outer : OneWordInsensitive (fun g x : G => g * x) ⊤ β) :
    Insensitive (fun g x : G => g * x) ⊤ (β + (1 - β) * ε) := by
  classical
  apply OneWordInsensitive.insensitive
  have hε := inner.1
  have hβ := outer.1
  have hβ' := outer.2.1
  have he' := inner.2.1
  have hpos : 0 < β + (1 - β) * ε := by nlinarith
  have hle : β + (1 - β) * ε ≤ 1 := by nlinarith
  apply oneWordInsensitive_of_indexed.{_,_,_,0} hpos hle
  intro ℓ hℓ
  obtain ⟨m, hm, hu⟩ := outer.2.2 ℓ hℓ
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  obtain ⟨n, hn, hv⟩ := inner.indexed_colors (Fin m) ((Fin m → G) → Fin ℓ)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Fin m × Fin n, inferInstance, inferInstance, fun χ => ?_⟩
  let χ' (vs : Fin m → Word G n) (bs : Fin m → G) := χ (fun ij => vs ij.1 ij.2 * bs ij.1)
  obtain ⟨vs, hdv, hcv⟩ := hv χ'
  let χ'' (bs : Fin m → G) := χ' (fun i => eval (fun g x : G => g*x) (vs i) 1) bs
  obtain ⟨u, hdu, hcu⟩ := hu χ''
  let w : IndexedVariableWord G G (Fin m × Fin n) := fun ij => amplifyLetter (u ij.1) (vs ij.1 ij.2)
  refine ⟨w, ?_, ?_⟩
  · change density (fun ij : Fin m × Fin n => amplifyLetter (u ij.1) (vs ij.1 ij.2)) = _
    rw [density_blocks u (fun i j => amplifyLetter (u i) (vs i j)) 1 ε]
    · rw [hdu]; ring
    · intro i
      cases hi : u i with
      | inl g =>
          have h : (fun j => amplifyLetter (.inl g) (vs i j)) = Sum.map (· * g) id ∘ vs i := by
            funext j; cases hj : vs i j <;> simp [amplifyLetter, hj]
          rw [h, density_map, hdv]; rfl
      | inr g =>
          have h : (fun j => amplifyLetter (.inr g) (vs i j)) =
              (fun j => Sum.inr ((vs i j).elim (· * g) id)) := by
            funext j; cases vs i j <;> simp [amplifyLetter]
          rw [h, density_variables]; rfl
  · intro x y _
    have he (x : G) : χ (eval (fun g x : G => g*x) w x) = χ'' (eval (fun g x : G => g*x) u x) := by
      let b (i : Fin m) := evalLetter (u i) x
      let input (i : Fin m) := x * (b i)⁻¹
      have hw : eval (fun g x : G => g*x) w x =
          (fun ij => eval (fun g x : G => g*x) (vs ij.1) (input ij.1) ij.2 * b ij.1) := by
        funext ij
        exact amplifyLetter_eval (u ij.1) (vs ij.1 ij.2) x
      rw [hw]
      exact congrFun (hcv input (fun _ => 1) (fun _ => trivial)) b
    exact (he x).trans ((hcu x y trivial).trans (he y).symm)

/-- Iterating amplification at a fixed strictly positive density. -/
theorem Insensitive.amplify_iterate [Fintype G] {ε : ℚ}
    (h : Insensitive (fun g x : G => g * x) ⊤ ε) (j : ℕ) :
    Insensitive (fun g x : G => g * x) ⊤ (1 - (1 - ε) ^ (j+1)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
      have hh := h.amplify ih.oneWord
      convert hh using 1
      rw [pow_succ (1 - ε) (j+1)]
      ring

/-- Elementary Bernoulli estimate for the loss on several orbits. -/
theorem one_sub_pow_le_mul {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (q : ℕ) :
    1 - (1-t)^q ≤ q * t := by
  have hn : 0 ≤ 1 - t := sub_nonneg.mpr h1
  induction q with
  | zero => simp
  | succ q ih =>
      rw [pow_succ, Nat.cast_succ]
      have hp : (1-t)^q ≤ 1 := pow_le_one₀ hn (by linarith)
      nlinarith

/-- From any positive regular density, obtain orbitwise insensitivity at a
density strictly larger than any prescribed `α < 1`. -/
theorem Insensitive.orbit_density_gt [Fintype G] {A : Type*} [Fintype A] [MulAction G A]
    {ε : ℚ} (h : Insensitive (fun g x : G => g*x) ⊤ ε) {α : ℚ}
    (hα : α < 1) : ∃ γ : ℚ, α < γ ∧ Insensitive (actionFamily G A) (MulAction.orbitRel G A) γ := by
  let q := Nat.card (Quotient (MulAction.orbitRel G A))
  have he := h.1
  have he' := h.2.1
  have hnonneg : 0 ≤ 1 - ε := sub_nonneg.mpr he'
  have hsmall : 0 < min (1/2 : ℚ) ((1-α)/(q+1)) := lt_min (by norm_num) (by positivity)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hsmall (show 1-ε < 1 by linarith)
  have hjpos : j ≠ 0 := by
    rintro rfl
    simp only [pow_zero, lt_min_iff] at hj
    norm_num at hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos
  let t := (1-ε)^(j+1)
  have ht0 : 0 ≤ t := pow_nonneg hnonneg _
  have ht1 : t ≤ 1 := pow_le_one₀ hnonneg (by linarith)
  have ht : t < (1-α)/(q+1) := (lt_min_iff.mp hj).2
  have ht' := (lt_div_iff₀ (show (0 : ℚ) < q+1 by positivity)).mp ht
  have hbound := one_sub_pow_le_mul ht0 ht1 q
  refine ⟨(1-t)^q, ?_, (h.amplify_iterate j).transfer⟩
  nlinarith

end Equipartitions
