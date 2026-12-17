/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.HalesJewett.Composition

/-! # Insensitivity on orbits

The union and join arguments are useful for arbitrary finite named
families closed under composition. Group actions are a special case.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

/-- Keep the classes of `R` selected by `s`; make every other point a singleton. -/
noncomputable def selectedRel {X : Type*} (R : Setoid X) (s : Finset (Quotient R)) : Setoid X := by
  classical
  exact Setoid.ker (fun x : X => if Quotient.mk R x ∈ s then Sum.inl (Quotient.mk R x) else Sum.inr x)

theorem selectedRel_iff {X : Type*} (R : Setoid X) (s : Finset (Quotient R)) (x y : X) :
    (selectedRel R s).r x y ↔ x = y ∨ (R.r x y ∧ Quotient.mk R x ∈ s) := by
  classical
  change (if Quotient.mk R x ∈ s then Sum.inl (Quotient.mk R x) else (Sum.inr x : Quotient R ⊕ X)) =
    (if Quotient.mk R y ∈ s then Sum.inl (Quotient.mk R y) else Sum.inr y) ↔ _
  by_cases hx : Quotient.mk R x ∈ s <;> by_cases hy : Quotient.mk R y ∈ s
  · simp only [hx, hy, ↓reduceIte, Sum.inl.injEq, Quotient.eq, and_true]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ R.refl _) id⟩
  · simp only [hx, hy, ↓reduceIte, reduceCtorEq, and_true, false_iff]
    rintro (rfl | h)
    · contradiction
    · exact hy ((Quotient.sound h) ▸ hx)
  · simp only [hx, hy, ↓reduceIte, reduceCtorEq, and_false, or_false, false_iff]
    intro h; subst y; contradiction
  · simp [hx, hy]

/-- Singleton relation, with all variable positions carrying a fixed name. -/
theorem insensitive_bot {X A F : Type*} [Nonempty F] [Fintype X] [Fintype A]
    (family : F → X → A) : Insensitive family ⊥ 1 := by
  classical
  apply OneWordInsensitive.insensitive
  refine ⟨by norm_num, le_rfl, fun ℓ hℓ => ⟨1, by omega, fun χ => ?_⟩⟩
  let f : F := Classical.choice inferInstance
  refine ⟨fun _ => Sum.inr f, density_variables (fun _ : Fin 1 => f), fun x y hxy => ?_⟩
  cases hxy
  rfl

/-- Join finitely many invariant relations at the product of their densities.
This version allows a different density on every invariant subset. -/
theorem insensitive_finset_sup {X F J : Type*} [Fintype X] [Nonempty F]
    (family : F → X → X) (relations : J → Setoid X) (δ : J → ℚ)
    (combine : F → F → F) (hc : ∀ f g x, family (combine f g) x = family f (family g x))
    (inv : ∀ j f x y, (relations j).r x y → (relations j).r (family f x) (family f y))
    (h : ∀ j, Insensitive family (relations j) (δ j)) (s : Finset J) :
    Insensitive family (s.sup relations) (∏ j ∈ s, δ j) := by
  classical
  have hinv (s : Finset J) (f : F) : s.sup relations ≤ Setoid.comap (family f) (s.sup relations) := by
    apply Finset.sup_le_iff.mpr
    intro j hj x y hxy
    exact (Finset.le_sup (f:=relations) hj) (inv j f x y hxy)
  induction s using Finset.induction_on with
  | empty => simpa using insensitive_bot family
  | @insert j s hj ih =>
      have hh := ih.join (h j) (fun f x y hr => hinv s f hr)
      have he := hh.oneWord.mono_family (h := family) (fun p => ⟨combine p.1 p.2, funext (hc p.1 p.2)⟩)
      simpa [Finset.sup_insert, Finset.prod_insert hj, sup_comm] using he.insensitive

/-- Finite unions of invariant classes, with the exact product density. -/
theorem insensitive_selected_union {X F : Type*} [Fintype X] [Nonempty F]
    (family : F → X → X) (R : Setoid X) (ε : ℚ)
    (inside : ∀ f x, R.r (family f x) x)
    (combine : F → F → F) (hcombine : ∀ f g x, family (combine f g) x = family f (family g x))
    (hc : ∀ c : Quotient R, Insensitive family (selectedRel R {c}) ε) :
    ∀ s : Finset (Quotient R), Insensitive family (selectedRel R s) (ε ^ s.card) := by
  classical
  have preserves (s : Finset (Quotient R)) (f : F) (x y : X)
      (hxy : (selectedRel R s).r x y) : (selectedRel R s).r (family f x) (family f y) := by
    rw [selectedRel_iff] at hxy ⊢
    rcases hxy with rfl | ⟨hxy, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨R.trans (inside f x) (R.trans hxy (R.symm (inside f y))),
        (Quotient.sound (inside f x)).symm ▸ hx⟩
  intro s
  have hh := insensitive_finset_sup family (fun c : Quotient R => selectedRel R {c}) (fun _ => ε)
    combine hcombine (fun c => preserves {c}) hc s
  have hle : selectedRel R s ≤ s.sup (fun c => selectedRel R {c}) := by
    intro x y hxy
    rcases (selectedRel_iff _ _ _ _).1 hxy with rfl | ⟨hrel,hmem⟩
    · exact (s.sup (fun c => selectedRel R {c})).refl _
    · exact (Finset.le_sup (f:=fun c => selectedRel R {c}) hmem)
        ((selectedRel_iff _ _ _ _).2 (Or.inr ⟨hrel, by simp⟩))
  simpa [Finset.prod_const] using (hh.oneWord.mono_rel hle).insensitive

/-- Combine the class-wise properties, preserving the specified density power. -/
theorem insensitive_union {X F : Type*} [Fintype X] [Nonempty F]
    (family : F → X → X) (R : Setoid X) (ε : ℚ)
    (inside : ∀ f x, R.r (family f x) x)
    (combine : F → F → F) (hcombine : ∀ f g x, family (combine f g) x = family f (family g x))
    (hc : ∀ c : Quotient R, Insensitive family (selectedRel R {c}) ε) :
    Insensitive family R (ε ^ Nat.card (Quotient R)) := by
  classical
  let : Fintype (Quotient R) := Fintype.ofFinite _
  have h := insensitive_selected_union family R ε inside combine hcombine hc Finset.univ
  have hle : R ≤ selectedRel R Finset.univ := by
    intro x y hxy
    exact (selectedRel_iff R _ x y).2 (Or.inr ⟨hxy, Finset.mem_univ _⟩)
  simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using (h.oneWord.mono_rel hle).insensitive

section GroupAction

variable {G A : Type*} [Group G] [Fintype A] [MulAction G A]

/-- Extend the regular action on one orbit, with singleton classes outside it. -/
theorem Insensitive.transfer_class {ε : ℚ}
    (h : Insensitive (fun g x : G => g * x) ⊤ ε)
    (c : Quotient (MulAction.orbitRel G A)) :
    Insensitive (actionFamily G A) (selectedRel (MulAction.orbitRel G A) {c}) ε := by
  classical
  let x₀ : A := Quotient.out c
  let η : G → A := fun g => g • x₀
  have hsurj (x : A) (hx : Quotient.mk (MulAction.orbitRel G A) x = c) : ∃ g, x = η g := by
    have hr : (MulAction.orbitRel G A).r x x₀ := Quotient.exact (hx.trans (Quotient.out_eq c).symm)
    obtain ⟨g, hg⟩ := hr
    exact ⟨g, hg.symm⟩
  apply OneWordInsensitive.insensitive
  refine h.oneWord.extend η η (fun g x => (mul_smul g x x₀).symm) ?_
  intro x y hxy
  rcases (selectedRel_iff _ _ _ _).1 hxy with rfl | ⟨hxy, hx⟩
  · exact Or.inl rfl
  have hx' : Quotient.mk (MulAction.orbitRel G A) x = c := Finset.mem_singleton.mp hx
  have hy' : Quotient.mk (MulAction.orbitRel G A) y = c := (Quotient.sound hxy).symm.trans hx'
  obtain ⟨a, ha⟩ := hsurj x hx'
  obtain ⟨b, hb⟩ := hsurj y hy'
  exact Or.inr ⟨a, b, ha, hb, trivial⟩

/-- The regular action transfers to any finite action, with a density loss
of one factor per orbit. No faithfulness or transitivity is assumed. -/
theorem Insensitive.transfer {ε : ℚ}
    (h : Insensitive (fun g x : G => g * x) ⊤ ε) :
    Insensitive (actionFamily G A) (MulAction.orbitRel G A)
      (ε ^ Nat.card (Quotient (MulAction.orbitRel G A))) := by
  apply insensitive_union (actionFamily G A) (MulAction.orbitRel G A) ε
    (fun g x => ⟨g, rfl⟩) (· * ·) (fun g h x => mul_smul g h x)
  exact h.transfer_class

/-- Transfer at the same density to a transitive action. -/
theorem Insensitive.transfer_transitive {ε : ℚ} [Nonempty A] [MulAction.IsPretransitive G A]
    (h : Insensitive (fun g x : G => g * x) ⊤ ε) :
    Insensitive (actionFamily G A) (MulAction.orbitRel G A) ε := by
  classical
  let x₀ : A := Classical.choice inferInstance
  let η : G → A := fun g => g • x₀
  apply OneWordInsensitive.insensitive
  refine h.oneWord.extend η η (fun g x => (mul_smul g x x₀).symm) ?_
  intro x y hxy
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x₀ x
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq G x₀ y
  exact Or.inr ⟨a, b, ha.symm, hb.symm, trivial⟩

end GroupAction

/-- Independent coordinate actions on a product. The result is stated for
named families with closed composition, not just abstract groups. -/
theorem Insensitive.product {X Y F H : Type*} [Fintype X] [Fintype Y] [Nonempty F] [Nonempty H]
    {f : F → X → X} {h : H → Y → Y} {R : Setoid X} {S : Setoid Y} {ε β : ℚ}
    (hf : Insensitive f R ε) (hh : Insensitive h S β)
    (insideF : ∀ i x, R.r (f i x) x) (insideH : ∀ i y, S.r (h i y) y)
    (compF : F → F → F) (hcF : ∀ i j x, f (compF i j) x = f i (f j x))
    (compH : H → H → H) (hcH : ∀ i j y, h (compH i j) y = h i (h j y)) :
    ∃ δ : ℚ, Insensitive (fun p : F × H => fun xy : X × Y => (f p.1 xy.1, h p.2 xy.2)) (R.prod S) δ := by
  classical
  let R' : Setoid (X × Y) := R.prod ⊥
  let S' : Setoid (X × Y) := (⊥ : Setoid X).prod S
  let f' (i : F) (xy : X × Y) := (f i xy.1, xy.2)
  let h' (i : H) (xy : X × Y) := (xy.1, h i xy.2)
  have hF : Insensitive f' R' (ε ^ Nat.card (Quotient R')) := by
    apply insensitive_union f' R' ε (fun i xy => ⟨insideF i xy.1, rfl⟩) compF
      (fun i j xy => Prod.ext (hcF i j xy.1) rfl)
    intro c
    let xy₀ := Quotient.out c
    let ι (x : X) := (x, xy₀.2)
    apply OneWordInsensitive.insensitive
    refine hf.oneWord.extend ι ι (fun i x => rfl) ?_
    intro xy zw hrel
    rcases (selectedRel_iff _ _ _ _).1 hrel with rfl | ⟨hr, hclass⟩
    · exact Or.inl rfl
    have h₀ : R'.r xy xy₀ := Quotient.exact ((Finset.mem_singleton.mp hclass).trans (Quotient.out_eq c).symm)
    exact Or.inr ⟨xy.1, zw.1, Prod.ext rfl h₀.2, Prod.ext rfl (hr.2.symm.trans h₀.2), hr.1⟩
  have hH : Insensitive h' S' (β ^ Nat.card (Quotient S')) := by
    apply insensitive_union h' S' β (fun i xy => ⟨rfl, insideH i xy.2⟩) compH
      (fun i j xy => Prod.ext rfl (hcH i j xy.2))
    intro c
    let xy₀ := Quotient.out c
    let ι (y : Y) := (xy₀.1, y)
    apply OneWordInsensitive.insensitive
    refine hh.oneWord.extend ι ι (fun i y => rfl) ?_
    intro xy zw hrel
    rcases (selectedRel_iff _ _ _ _).1 hrel with rfl | ⟨hr, hclass⟩
    · exact Or.inl rfl
    have h₀ : S'.r xy xy₀ := Quotient.exact ((Finset.mem_singleton.mp hclass).trans (Quotient.out_eq c).symm)
    exact Or.inr ⟨xy.2, zw.2, Prod.ext h₀.1 rfl, Prod.ext (hr.1.symm.trans h₀.1) rfl, hr.2⟩
  have hj := hF.join hH (fun i x y hr => ⟨hr.1, congrArg (h i) hr.2⟩)
  have hle : R.prod S ≤ R' ⊔ S' := by
    intro x y hxy
    exact (R' ⊔ S').trans ((le_sup_left : R' ≤ R' ⊔ S') (show R'.r x (y.1, x.2) from ⟨hxy.1, rfl⟩))
      ((le_sup_right : S' ≤ R' ⊔ S') (show S'.r (y.1, x.2) y from ⟨rfl, hxy.2⟩))
  exact ⟨_, (hj.oneWord.mono_rel hle).insensitive⟩

end Equipartitions
