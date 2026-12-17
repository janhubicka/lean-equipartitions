/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.HalesJewett.Statements

/-! # Products of insensitivity witnesses

All the witness lengths are selected before the coloring. The rectangular
presentation makes the repetitions to a common length explicit.
-/

@[expose] public section

set_option autoImplicit false

namespace Equipartitions
open VariableWord

universe u v w s

variable {X : Type u} {A : Type v} {F : Type w} {family : F → X → A} {R : Setoid X} {ε : ℚ}

/-- One-word form with an arbitrary finite nonempty palette. -/
theorem OneWordInsensitive.colors (h : OneWordInsensitive family R ε)
    (C : Type*) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, 0 < n ∧ ∀ χ : Word A n → C,
      ∃ w : VariableWord A F n, density w = ε ∧
        ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y) := by
  classical
  let e := Fintype.equivFin C
  obtain ⟨n, hn, hnw⟩ := h.2.2 (Fintype.card C) (Fintype.card_pos (α := C))
  refine ⟨n, hn, fun χ => ?_⟩
  obtain ⟨w, hw, hc⟩ := hnw (e ∘ χ)
  exact ⟨w, hw, fun x y hxy => e.injective (hc x y hxy)⟩

/-- Reindexing a coloring and its word witnesses from a finite position type. -/
theorem oneWordInsensitive_of_indexed (hε : 0 < ε) (hε' : ε ≤ 1)
    (hw : ∀ ℓ : ℕ, 0 < ℓ → ∃ (I : Type*) (_ : Fintype I), Nonempty I ∧
      ∀ χ : (I → A) → Fin ℓ, ∃ w : IndexedVariableWord A F I, density w = ε ∧
        ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y)) :
    OneWordInsensitive family R ε := by
  classical
  refine ⟨hε, hε', fun ℓ hℓ => ?_⟩
  obtain ⟨I, fI, neI, hI⟩ := hw ℓ hℓ
  let := fI
  let := neI
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, Fintype.card_pos, fun χ => ?_⟩
  obtain ⟨w, hd, hc⟩ := hI (fun v => χ (v ∘ e.symm))
  exact ⟨w ∘ e.symm, (density_reindex w e.symm).trans hd, hc⟩

/-- A single product step at specified lengths, with no further choice of
length. The two palettes have cardinalities |C|^|X| and |C|^(|A|^(ka)). -/
private theorem products_step_on (D : ℚ → Prop) (Q : A ⊕ F → Prop) [Fintype A] [Fintype X] (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (C : Type s)
    (hprev : ∀ χ : (Fin k → Word A a) → (X → C),
      ∃ w : Fin k → VariableWord A F a,
        (∀ i, D (density (w i))) ∧ (∀ i j, Q (w i j)) ∧
        ∀ xs ys : Fin k → X, (∀ i, R.r (xs i) (ys i)) →
          χ (fun i => eval family (w i) (xs i)) = χ (fun i => eval family (w i) (ys i)))
    (hlast : ∀ χ : Word A b → ((Fin k → Word A a) → C),
      ∃ w : VariableWord A F b, D (density w) ∧ (∀ j, Q (w j)) ∧
        ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y)) :
    ∀ χ : (Fin (k+1) → Word A (a*b)) → C,
      ∃ w : Fin (k+1) → VariableWord A F (a*b),
        (∀ i, D (density (w i))) ∧ (∀ i j, Q (w i j)) ∧
        ∀ xs ys : Fin (k+1) → X, (∀ i, R.r (xs i) (ys i)) →
          χ (fun i => eval family (w i) (xs i)) = χ (fun i => eval family (w i) (ys i)) := by
  classical
  let : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  intro χ
  let left : Word A a → Word A (a * b) := fun v i => v (e.symm i).1
  let right : Word A b → Word A (a * b) := fun v i => v (e.symm i).2
  let χ' (u : Fin k → Word A a) (v : Word A b) : C :=
    χ (Fin.cons (right v) (fun i => left (u i)))
  obtain ⟨v, hv, hvQ, hc⟩ := hlast (fun z u => χ' u z)
  obtain ⟨u, hu, huQ, he⟩ := hprev (fun z x => χ' z (eval family v x))
  let w : Fin (k + 1) → VariableWord A F (a * b) :=
    Fin.cons (fun i => v (e.symm i).2) (fun j i => u j (e.symm i).1)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change D (density ((fun ij : Fin a × Fin b => v ij.2) ∘ e.symm))
      rw [density_reindex, density_repeat_right]; exact hv
    · change D (density ((fun ij : Fin a × Fin b => u j ij.1) ∘ e.symm))
      rw [density_reindex, density_repeat_left]; exact hu j
  · intro i j
    exact Fin.cases (motive:=fun i => Q (w i j)) (hvQ _) (fun t => huQ t _) i
  · intro xs ys hxy
    let ux := fun j : Fin k => eval family (u j) (xs j.succ)
    let uy := fun j : Fin k => eval family (u j) (ys j.succ)
    have eqx : (fun i => eval family (w i) (xs i)) =
        Fin.cons (right (eval family v (xs 0))) (fun j => left (ux j)) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have eqy : (fun i => eval family (w i) (ys i)) =
        Fin.cons (right (eval family v (ys 0))) (fun j => left (uy j)) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [eqx, eqy]
    change χ' ux (eval family v (xs 0)) = χ' uy (eval family v (ys 0))
    exact (congrFun (he (fun j => xs j.succ) (fun j => ys j.succ)
      (fun j => hxy j.succ)) (xs 0)).trans (congrFun (hc (xs 0) (ys 0) (hxy 0)) uy)

/-- Product lemma preserving any condition on density and any pointwise
restriction on formal symbols. Take the density predicate to be equality
to a fixed rational, or strictly positive density. The pointwise predicate
may restrict the constant letters. -/
theorem products_colors_on [Fintype A] [Fintype X] (D : ℚ → Prop) (Q : A ⊕ F → Prop)
    (h : ∀ ℓ : ℕ, 0 < ℓ → ∃ n : ℕ, 0 < n ∧
      ∀ χ : Word A n → Fin ℓ, ∃ w : VariableWord A F n,
        D (density w) ∧ (∀ j, Q (w j)) ∧
        ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y)) (k : ℕ) :
    ∀ (C : Type (max u v s)) [Fintype C] [Nonempty C],
      ∃ n : ℕ, 0 < n ∧ ∀ χ : (Fin k → Word A n) → C,
        ∃ w : Fin k → VariableWord A F n,
          (∀ i, D (density (w i))) ∧ (∀ i j, Q (w i j)) ∧
          ∀ xs ys : Fin k → X, (∀ i, R.r (xs i) (ys i)) →
            χ (fun i => eval family (w i) (xs i)) = χ (fun i => eval family (w i) (ys i)) := by
  classical
  induction k with
  | zero =>
      intro C _ _
      refine ⟨1, by omega, fun χ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i _ => Fin.elim0 i, ?_⟩⟩
      intro xs ys hxy
      congr 1
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      intro C _ _
      -- Earlier blocks must be insensitive for every input of the new block.
      obtain ⟨a, ha, hprev⟩ := ih (X → C)
      -- The new block must be insensitive for every tuple of earlier words.
      let e := Fintype.equivFin ((Fin k → Word A a) → C)
      obtain ⟨b, hb, H⟩ := h _ (Fintype.card_pos (α:= (Fin k → Word A a) → C))
      have hlast (χ : Word A b → ((Fin k → Word A a) → C)) :
          ∃ w : VariableWord A F b, D (density w) ∧ (∀ j, Q (w j)) ∧
          ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y) := by
        obtain ⟨w,hd,hQ,hc⟩ := H (e ∘ χ)
        exact ⟨w,hd,hQ,fun x y hxy => e.injective (hc x y hxy)⟩
      exact ⟨a*b, Nat.mul_pos ha hb, products_step_on D Q k a b ha hb C hprev hlast⟩

/-- Product lemma (the manuscript's `lem:products`). -/
theorem OneWordInsensitive.insensitive [Fintype A] [Fintype X]
    (h : OneWordInsensitive family R ε) : Insensitive family R ε := by
  refine ⟨h.1, h.2.1, fun k ℓ _ hℓ => ?_⟩
  let : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have hOn (l : ℕ) (hl : 0 < l) :
      ∃ n : ℕ, 0 < n ∧ ∀ χ : Word A n → Fin l, ∃ w : VariableWord A F n,
        density w = ε ∧ (∀ j : Fin n, True) ∧
        ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y) := by
    obtain ⟨n,hn,H⟩ := h.2.2 l hl
    exact ⟨n,hn,fun χ => by obtain ⟨w,hd,hc⟩ := H χ; exact ⟨w,hd,fun _ => trivial,hc⟩⟩
  obtain ⟨n, hn, hw⟩ := products_colors_on (· = ε) (fun _ => True) hOn k (ULift.{max u v} (Fin ℓ))
  refine ⟨n, hn, fun χ => ?_⟩
  obtain ⟨vs, hd, _, hc⟩ := hw (ULift.up ∘ χ)
  exact ⟨vs, hd, fun xs ys hxy => congrArg ULift.down (hc xs ys hxy)⟩

theorem Insensitive.oneWord (h : Insensitive family R ε) : OneWordInsensitive family R ε := by
  refine ⟨h.1, h.2.1, fun ℓ hℓ => ?_⟩
  obtain ⟨n, hn, hw⟩ := h.2.2 1 ℓ (by omega) hℓ
  refine ⟨n, hn, fun χ => ?_⟩
  obtain ⟨vs, hd, he⟩ := hw (fun z => χ (z 0))
  exact ⟨vs 0, hd 0, fun x y hxy => he (fun _ => x) (fun _ => y) (fun _ => hxy)⟩

/-- Any finite nonempty set of blocks can be used in the product lemma. -/
theorem Insensitive.indexed_colors (h : Insensitive family R ε)
    (J C : Type*) [Fintype J] [Nonempty J] [Fintype C] [Nonempty C] :
    ∃ n : ℕ, 0 < n ∧ ∀ χ : (J → Word A n) → C,
      ∃ vs : J → VariableWord A F n,
        (∀ j, density (vs j) = ε) ∧
        ∀ xs ys : J → X, (∀ j, R.r (xs j) (ys j)) →
          χ (fun j => eval family (vs j) (xs j)) = χ (fun j => eval family (vs j) (ys j)) := by
  classical
  let e := Fintype.equivFin J
  let f := Fintype.equivFin C
  obtain ⟨n, hn, hw⟩ := h.2.2 (Fintype.card J) (Fintype.card C) Fintype.card_pos Fintype.card_pos
  refine ⟨n, hn, fun χ => ?_⟩
  obtain ⟨vs, hd, hc⟩ := hw (fun z => f (χ (z ∘ e)))
  refine ⟨vs ∘ e, fun j => hd (e j), fun xs ys hxy => f.injective ?_⟩
  have hh := hc (xs ∘ e.symm) (ys ∘ e.symm) (fun i => hxy (e.symm i))
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hh

end Equipartitions
