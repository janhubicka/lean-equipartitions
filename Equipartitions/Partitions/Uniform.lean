/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Words.Rearrangements

/-! # Uniform class maps

Uniformity is exact equality of all fibre cardinalities; composing with a
merger scales multiplicities by the common fibre size.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions

/-- All fibres have a common size. -/
def Uniform {I B : Type*} (v : I → B) : Prop := ∀ a b, content v a = content v b


/-- Compose through a uniform map, multiplying all fibre counts by its common size. -/
theorem Uniform.scale {I B A : Type*} [Fintype I] [Fintype B] {v : I → B}
    (hv : Uniform v) (b : B) (f : B → A) (a : A) :
    content (f ∘ v) a = content v b * content f a := by
  classical
  rw [content_comp, show content f a = _ from count_eq_sum (fun x => f x = a), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [hv i b, mul_ite]

/-- The common fibre size times the number of labels equals the total size. -/
theorem Uniform.size {n k : ℕ} {u : Word (Fin k) n} (hu : Uniform u) (i : Fin k) :
    k * content u i = n := by
  simpa only [hu _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using content_total u

end Equipartitions
