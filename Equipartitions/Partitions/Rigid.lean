/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Words.Basic
public import Mathlib.Order.Setoid.Basic

/-! # Rigid surjections

A rigid surjection labels equivalence classes by the order of their first
occurrences. Kernels translate class maps to mathlib's equivalence relations.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions

/-- Each label occurs, with first occurrences in increasing order. -/
def Rigid {n k : ℕ} (f : Fin n → Fin k) : Prop :=
  Function.Surjective f ∧ ∀ i j, i < j → ∀ x, f x = j → ∃ y < x, f y = i

theorem Rigid.comp {n m k : ℕ} {f : Fin m → Fin k} {g : Fin n → Fin m}
    (hf : Rigid f) (hg : Rigid g) : Rigid (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun i j h x hx => ?_⟩
  obtain ⟨a,ha,hi⟩ := hf.2 i j h (g x) hx
  obtain ⟨b,hb,he⟩ := hg.2 a (g x) ha x rfl
  exact ⟨b,hb,by simp [he,hi]⟩

/-- A rigid map is surjective. -/
theorem Rigid.surjective {n k : ℕ} {f : Fin n → Fin k} (hf : Rigid f) :
    Function.Surjective f := hf.1

/-- Extending an already rigid prefix preserves rigidity. -/
theorem Rigid.of_prefix {n d D : ℕ} (h : d ≤ n) (v : Fin n → Fin D)
    (hv : Rigid (v ∘ Fin.castLE h)) : Rigid v := by
  constructor
  · intro j
    obtain ⟨i,hi⟩ := hv.1 j
    exact ⟨_,hi⟩
  intro i j hij x hx
  by_cases hx' : x.val < d
  · obtain ⟨y,hy,he⟩ := hv.2 i j hij ⟨x.val,hx'⟩ hx
    exact ⟨Fin.castLE h y,hy,he⟩
  obtain ⟨y,hy⟩ := hv.1 i
  exact ⟨Fin.castLE h y,show y.val < x.val by omega,hy⟩

/-- A class map constant on the fibres of another is obtained by a rigid
merger. Thus the statements above cover *all* coarsenings. -/
theorem Rigid.factor {n D k : ℕ} {P : Word (Fin D) n} {F : Word (Fin k) n}
    (hP : Rigid P) (hF : Rigid F) (h : ∀ i j, P i = P j → F i = F j) :
    ∃ f : Fin D → Fin k, Rigid f ∧ F = f ∘ P := by
  classical
  obtain ⟨s,hs⟩ := hP.1.hasRightInverse
  let f := F ∘ s
  have he (i : Fin n) : F i = f (P i) := h _ _ (hs _).symm
  refine ⟨f,⟨?_,?_⟩,funext he⟩
  · intro j
    obtain ⟨x,hx⟩ := hF.1 j
    exact ⟨P x,(he x).symm.trans hx⟩
  intro i j hij a ha
  let S := Finset.univ.filter (fun x => P x = a)
  have non : S.Nonempty := ⟨s a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs a⟩⟩
  let x := S.min' non
  have hx : P x = a := (Finset.mem_filter.mp (S.min'_mem non)).2
  obtain ⟨y,hy,hi⟩ := hF.2 i j hij x (by rw [he,hx,ha])
  refine ⟨P y,?_,(he y).symm.trans hi⟩
  by_contra! hle
  have low : ∀ z, P z = a → x ≤ z := fun z hz =>
    S.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  rcases hle.eq_or_lt with heq|hlt
  · exact hy.not_ge (low y heq.symm)
  obtain ⟨z,hz,hza⟩ := hP.2 a (P y) hlt y rfl
  exact (hz.trans hy).not_ge (low z hza)


/-- A coarsening of a rigid kernel factors through a rigid merger. -/
theorem Rigid.factor_ker {n m k : ℕ} {P : Fin n → Fin m} {F : Fin n → Fin k}
    (hP : Rigid P) (hF : Rigid F) (h : Setoid.ker P ≤ Setoid.ker F) :
    ∃ f : Fin m → Fin k, Rigid f ∧ F = f ∘ P :=
  hP.factor hF (fun _ _ hp => h hp)

/-- The kernel order is precisely composition by a rigid merger. -/
theorem Rigid.ker_le_iff {n m k : ℕ} {P : Fin n → Fin m} {F : Fin n → Fin k}
    (hP : Rigid P) (hF : Rigid F) :
    Setoid.ker P ≤ Setoid.ker F ↔ ∃ f : Fin m → Fin k, Rigid f ∧ F = f ∘ P := by
  refine ⟨hP.factor_ker hF, ?_⟩
  rintro ⟨f, _, rfl⟩ i j hij
  exact congrArg f hij

end Equipartitions
