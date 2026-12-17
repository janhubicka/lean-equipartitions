/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.HalesJewett.Products
public import Equipartitions.Words.Blocks

/-! # Relabeling, composition, and joins of insensitivity properties -/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

/-- Relabel both the input points and the output alphabet. The target
relation may be smaller than the pullback of the source relation. -/
theorem OneWordInsensitive.relabel {X A F X' A' F' : Type*}
    {family : F → X → A} {family' : F' → X' → A'}
    {R : Setoid X} {R' : Setoid X'} {ε : ℚ}
    (h : OneWordInsensitive family R ε) (θ : X' → X) (η : A → A') (name : F → F')
    (hn : ∀ f x, family' (name f) x = η (family f (θ x)))
    (hr : ∀ x y, R'.r x y → R.r (θ x) (θ y)) :
    OneWordInsensitive family' R' ε := by
  refine ⟨h.1, h.2.1, fun ℓ hℓ => ?_⟩
  obtain ⟨n, hnpos, hv⟩ := h.2.2 ℓ hℓ
  refine ⟨n, hnpos, fun χ => ?_⟩
  obtain ⟨v, hd, hc⟩ := hv (fun w => χ (η ∘ w))
  refine ⟨Sum.map η name ∘ v, (density_map v η name).trans hd, fun x y hxy => ?_⟩
  have he (z : X') : eval family' (Sum.map η name ∘ v) z = η ∘ eval family v (θ z) := by
    funext i
    cases hi : v i <;> simp [eval, hi, hn]
  rw [he, he]
  exact hc (θ x) (θ y) (hr x y hxy)

/-- An observation about adding or renaming maps follows from relabeling. -/
theorem OneWordInsensitive.mono_family {X A F H : Type*}
    {f : F → X → A} {h : H → X → A} {R : Setoid X} {ε : ℚ}
    (hf : OneWordInsensitive f R ε) (hn : ∀ i, ∃ j, h j = f i) :
    OneWordInsensitive h R ε := by
  classical
  choose name hname using hn
  exact hf.relabel id id name (fun i x => congrFun (hname i) x) (fun _ _ hr => hr)

theorem OneWordInsensitive.mono_rel {X A F : Type*} {family : F → X → A}
    {R S : Setoid X} {ε : ℚ} (h : OneWordInsensitive family R ε) (hSR : S ≤ R) :
    OneWordInsensitive family S ε :=
  h.relabel id id id (fun _ _ => rfl) (fun _ _ hr => hSR hr)

theorem Insensitive.relabel {X A F X' A' F' : Type*}
    [Fintype X'] [Fintype A']
    {family : F → X → A} {family' : F' → X' → A'}
    {R : Setoid X} {R' : Setoid X'} {ε : ℚ}
    (h : Insensitive family R ε) (θ : X' → X) (η : A → A') (name : F → F')
    (hn : ∀ f x, family' (name f) x = η (family f (θ x)))
    (hr : ∀ x y, R'.r x y → R.r (θ x) (θ y)) : Insensitive family' R' ε :=
  (h.oneWord.relabel θ η name hn hr).insensitive

/-- Extend the family to a larger domain/alphabet. New inputs have singleton
classes; constants in the constructed word still come from the old alphabet. -/
theorem OneWordInsensitive.extend_on {X A F X' A' : Type*}
    {family : F → X → A} {family' : F → X' → A'}
    {R : Setoid X} {R' : Setoid X'} {ε : ℚ}
    (h : OneWordInsensitive family R ε) (ι : X → X') (η : A → A')
    (hn : ∀ f x, family' f (ι x) = η (family f x))
    (hr : ∀ x y, R'.r x y → x = y ∨ ∃ a b, x = ι a ∧ y = ι b ∧ R.r a b) :
    ∀ ℓ : ℕ, 0 < ℓ → ∃ n : ℕ, 0 < n ∧
      ∀ χ : Word A' n → Fin ℓ, ∃ w : VariableWord A' F n,
        density w = ε ∧ (∀ j a, w j = .inl a → a ∈ Set.range η) ∧
        ∀ x y, R'.r x y → χ (eval family' w x) = χ (eval family' w y) := by
  intro ℓ hℓ
  obtain ⟨n, hnpos, hv⟩ := h.2.2 ℓ hℓ
  refine ⟨n, hnpos, fun χ => ?_⟩
  obtain ⟨v, hd, hc⟩ := hv (fun w => χ (η ∘ w))
  refine ⟨Sum.map η id ∘ v, (density_map v η id).trans hd, ?_, fun x y hxy => ?_⟩
  · intro j a ha
    cases hv : v j with
    | inl b => exact ⟨b,by simpa [hv] using ha⟩
    | inr b => simp [hv] at ha
  rcases hr x y hxy with rfl | ⟨a,b,rfl,rfl,hab⟩
  · rfl
  have he (z : X) : eval family' (Sum.map η id ∘ v) (ι z) = η ∘ eval family v z := by
    funext i
    cases hi : v i <;> simp [eval, hi, hn]
  rw [he, he]
  exact hc a b hab

/-- Unrestricted form used by the group-action transfer arguments. -/
theorem OneWordInsensitive.extend {X A F X' A' : Type*}
    {family : F → X → A} {family' : F → X' → A'}
    {R : Setoid X} {R' : Setoid X'} {ε : ℚ}
    (h : OneWordInsensitive family R ε) (ι : X → X') (η : A → A')
    (hn : ∀ f x, family' f (ι x) = η (family f x))
    (hr : ∀ x y, R'.r x y → x = y ∨ ∃ a b, x = ι a ∧ y = ι b ∧ R.r a b) :
    OneWordInsensitive family' R' ε := by
  refine ⟨h.1,h.2.1,fun ℓ hℓ => ?_⟩
  obtain ⟨n,hn',H⟩ := h.extend_on ι η hn hr ℓ hℓ
  exact ⟨n,hn',fun χ => by obtain ⟨w,hd,_,hc⟩ := H χ; exact ⟨w,hd,hc⟩⟩

/-- Extension observation, including the original constant alphabet
for every word of a product. -/
theorem Insensitive.extend_on {X A F X' A' : Type*} [Fintype X'] [Fintype A']
    {family : F → X → A} {family' : F → X' → A'}
    {R : Setoid X} {R' : Setoid X'} {ε : ℚ}
    (h : Insensitive family R ε) (ι : X → X') (η : A → A')
    (hn : ∀ f x, family' f (ι x) = η (family f x))
    (hr : ∀ x y, R'.r x y → x = y ∨ ∃ a b, x = ι a ∧ y = ι b ∧ R.r a b) :
    ∀ k ℓ : ℕ, 0 < ℓ → ∃ n : ℕ, 0 < n ∧
      ∀ χ : (Fin k → Word A' n) → Fin ℓ, ∃ w : Fin k → VariableWord A' F n,
        (∀ i, density (w i) = ε) ∧
        (∀ i j a, w i j = .inl a → a ∈ Set.range η) ∧
        ∀ xs ys : Fin k → X', (∀ i, R'.r (xs i) (ys i)) →
          χ (fun i => eval family' (w i) (xs i)) = χ (fun i => eval family' (w i) (ys i)) := by
  classical
  intro k ℓ hℓ
  let : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  let Q : A' ⊕ F → Prop := fun b => ∀ a, b = .inl a → a ∈ Set.range η
  obtain ⟨n,hn',H⟩ := products_colors_on.{_,_,_,0} (· = ε) Q (h.oneWord.extend_on ι η hn hr) k (ULift (Fin ℓ))
  refine ⟨n,hn',fun χ => ?_⟩
  obtain ⟨w,hd,hQ,hc⟩ := H (ULift.up ∘ χ)
  exact ⟨w,hd,hQ,fun xs ys hxy => congrArg ULift.down (hc xs ys hxy)⟩

/-- The two forms of one block in the composition lemma. -/
def composeBlock {Y A F H B I : Type*} (h : H → Y → A) (representative : B → Y)
    (a : B ⊕ F) (v : IndexedVariableWord A H I) : IndexedVariableWord A (H × F) I :=
  match a with
  | .inl b => Sum.inl ∘ eval h v (representative b)
  | .inr f => Sum.map id (fun j => (j, f)) ∘ v

/-- Composition lemma, in a form allowing a quotient to be presented by
any surjective map with the same kernel. -/
theorem Insensitive.compose {X Y A B F H : Type*} [Fintype X] [Fintype A]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X} {ε β : ℚ}
    (inner : Insensitive h R ε) (q : Y → B) (rep : B → Y)
    (hrep : ∀ y, R.r y (rep (q y)))
    (outer : OneWordInsensitive (fun j x => q (f j x)) S β) :
    Insensitive (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β * ε) := by
  classical
  apply OneWordInsensitive.insensitive
  have hε := inner.1
  have hβ := outer.1
  apply oneWordInsensitive_of_indexed.{_,_,_,0} (mul_pos hβ hε) (by nlinarith [inner.2.1, outer.2.1])
  intro ℓ hℓ
  obtain ⟨m, hm, hu⟩ := outer.2.2 ℓ hℓ
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  obtain ⟨n, hn, hv⟩ := inner.indexed_colors (Fin m) (Fin ℓ)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Fin m × Fin n, inferInstance, inferInstance, fun χ => ?_⟩
  obtain ⟨vs, hdv, hcv⟩ := hv (fun bs => χ fun ij => bs ij.1 ij.2)
  let χ' (b : Word B m) := χ (fun ij : Fin m × Fin n => eval h (vs ij.1) (rep (b ij.1)) ij.2)
  obtain ⟨u, hdu, hcu⟩ := hu χ'
  let w : IndexedVariableWord A (H × F) (Fin m × Fin n) := fun ij => composeBlock h rep (u ij.1) (vs ij.1) ij.2
  refine ⟨w, ?_, ?_⟩
  · change density (fun ij : Fin m × Fin n => composeBlock h rep (u ij.1) (vs ij.1) ij.2) = β * ε
    rw [density_blocks u (fun i => composeBlock h rep (u i) (vs i)) ε 0]
    · rw [hdu]; ring
    · intro i
      cases hi : u i with
      | inl b => simp [composeBlock, Function.comp_def]
      | inr j => simp [composeBlock, density_map, hdv]
  · intro x y hxy
    let input (x : X) (i : Fin m) : Y := (u i).elim rep (fun j => f j x)
    have hh (z : X) : eval (fun p : H × F => fun x => h p.1 (f p.2 x)) w z =
        fun ij => eval h (vs ij.1) (input z ij.1) ij.2 := by
      funext ij
      cases hi : u ij.1 <;> cases hj : vs ij.1 ij.2 <;>
        simp [eval, w, input, composeBlock, hi, hj, Function.comp_def]
    have hR (z : X) (i : Fin m) : R.r (input z i)
        (rep (eval (fun j x => q (f j x)) u z i)) := by
      cases hi : u i with
      | inl b => simp [input, eval, hi]
      | inr j => simpa [input, eval, hi] using hrep (f j z)
    have he (z : X) : χ (eval (fun p : H × F => fun x => h p.1 (f p.2 x)) w z) =
        χ' (eval (fun j x => q (f j x)) u z) := by
      rw [hh]
      exact hcv (input z) (fun i => rep (eval (fun j x => q (f j x)) u z i)) (hR z)
    exact (he x).trans ((hcu x y hxy).trans (he y).symm)

/-- Ordinary quotient-map version of the composition lemma. -/
theorem Insensitive.compose_quotient {X Y A F H : Type*} [Fintype X] [Fintype A]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X} {ε β : ℚ}
    (inner : Insensitive h R ε)
    (outer : Insensitive (fun j x => Quotient.mk R (f j x)) S β) :
    Insensitive (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β * ε) := by
  classical
  exact inner.compose (Quotient.mk R) Quotient.out
    (fun y => Quotient.exact (Quotient.out_eq _).symm) outer.oneWord

/-- If the second family sends related inputs to related inputs, it is
insensitive modulo the first relation to the join of the two relations.
This lemma is stated for families, not necessarily group actions. -/
theorem Insensitive.join {X F H : Type*} [Fintype X]
    {f : F → X → X} {h : H → X → X} {R S : Setoid X} {ε β : ℚ}
    (hf : Insensitive f R ε) (hh : Insensitive h S β)
    (invariant : ∀ j x y, R.r x y → R.r (h j x) (h j y)) :
    Insensitive (fun p : F × H => fun x => f p.1 (h p.2 x)) (R ⊔ S) (β * ε) := by
  classical
  have hq : OneWordInsensitive (fun j x => Quotient.mk R (h j x)) S β :=
    hh.oneWord.relabel id (Quotient.mk R) id (fun _ _ => rfl) (fun _ _ hr => hr)
  have hj : OneWordInsensitive (fun j x => Quotient.mk R (h j x)) (R ⊔ S) β := by
    refine ⟨hq.1, hq.2.1, fun ℓ hℓ => ?_⟩
    obtain ⟨n, hn, hw⟩ := hq.2.2 ℓ hℓ
    refine ⟨n, hn, fun χ => ?_⟩
    obtain ⟨w, hd, hc⟩ := hw χ
    let c : X → Fin ℓ := fun x => χ (eval (fun j x => Quotient.mk R (h j x)) w x)
    have hr : R ≤ Setoid.ker c := by
      intro x y hxy
      change c x = c y
      unfold c
      congr 1
      funext i
      cases hw : w i with
      | inl b => simp [eval, hw]
      | inr j => simpa [eval, hw] using (Quotient.sound (invariant j x y hxy) : Quotient.mk R (h j x) = Quotient.mk R (h j y))
    have hs : S ≤ Setoid.ker c := fun _ _ hxy => hc _ _ hxy
    exact ⟨w, hd, fun x y hxy => (sup_le hr hs) hxy⟩
  exact hf.compose (Quotient.mk R) Quotient.out
    (fun y => Quotient.exact (Quotient.out_eq _).symm) hj

/-- Expand every formal variable into a fixed block of the same density.
The block can use a different family of variable maps. -/
theorem Insensitive.expand {X A B F H I : Type*} [Fintype X] [Fintype A]
    [Fintype I] [Nonempty I] {f : F → X → B} {h : H → X → A}
    {R : Setoid X} {ε δ : ℚ}
    (hf : Insensitive f R ε) (η : B → I → A) (blocks : F → IndexedVariableWord A H I)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : ∀ j, density (blocks j) = δ)
    (hev : ∀ j x, eval h (blocks j) x = η (f j x)) :
    Insensitive h R (ε * δ) := by
  classical
  apply OneWordInsensitive.insensitive
  apply oneWordInsensitive_of_indexed (mul_pos hf.1 hδ) (by nlinarith [hf.2.1])
  intro ℓ hℓ
  obtain ⟨n, hn, hw⟩ := hf.oneWord.2.2 ℓ hℓ
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨Fin n × I, inferInstance, inferInstance, fun χ => ?_⟩
  obtain ⟨w, hw, hc⟩ := hw (fun v => χ fun ij => η (v ij.1) ij.2)
  let block (a : B ⊕ F) : IndexedVariableWord A H I := a.elim (fun b => Sum.inl ∘ η b) blocks
  refine ⟨fun ij => block (w ij.1) ij.2, ?_, ?_⟩
  · rw [density_blocks w (fun i => block (w i)) δ 0]
    · rw [hw]; ring
    · intro i
      cases hi : w i <;> simp [block, hd, Function.comp_def]
  · intro x y hxy
    have he (z : X) : eval h (fun ij : Fin n × I => block (w ij.1) ij.2) z =
        fun ij => η (eval f w z ij.1) ij.2 := by
      funext ij
      cases hi : w ij.1 with
      | inl b => simp [block, eval, hi]
      | inr j => simpa [block, eval, hi] using congrFun (hev j z) ij.2
    rw [he, he]
    exact hc x y hxy

/-- A name that is already constant on each desired class gives density one. -/
theorem insensitive_of_constant_name {X A F : Type*} [Fintype X] [Fintype A]
    (family : F → X → A) (R : Setoid X) (f : F)
    (hf : ∀ x y, R.r x y → family f x = family f y) : Insensitive family R 1 := by
  apply OneWordInsensitive.insensitive
  refine ⟨by norm_num, le_rfl, fun ℓ hℓ => ⟨1, by omega, fun χ => ?_⟩⟩
  refine ⟨fun _ => Sum.inr f, density_variables (fun _ : Fin 1 => f), fun x y hxy => ?_⟩
  congr 1
  funext i
  exact hf x y hxy

end Equipartitions
