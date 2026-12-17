/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Words.Blocks
public import Mathlib.GroupTheory.Perm.Option

/-! # Contents of words and the coordinate-permutation action -/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions

/-- The content map records the number of occurrences of each letter. -/
noncomputable def content {I A : Type*} (w : I → A) (a : A) : ℕ := count (fun i => w i = a)

theorem content_reindex {I J A : Type*} (w : I → A) (e : J ≃ I) : content (w ∘ e) = content w := by
  funext a
  exact count.congr e (fun _ => Iff.rfl)

/-- Equal contents are equivalent to rearrangement by a permutation. -/
theorem content_eq_iff {I A : Type*} [Finite I] (v w : I → A) :
    content v = content w ↔ ∃ p : Equiv.Perm I, v ∘ p = w := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · let e (a : A) : {i : I // w i = a} ≃ {i : I // v i = a} := by
      let : Fintype {i : I // w i = a} := Fintype.ofFinite _
      let : Fintype {i : I // v i = a} := Fintype.ofFinite _
      apply Fintype.equivOfCardEq
      have h' := congrFun h.symm a
      simpa only [content, count, Nat.card_eq_fintype_card] using h'
    exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  · rintro ⟨p, hp⟩
    rw [← hp, content_reindex]

/-- The usual left action of a permutation of positions on a word. -/
@[instance_reducible] def wordAction (I A : Type*) : MulAction (Equiv.Perm I) (I → A) where
  smul p w := w ∘ p.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Mathlib's orbit relation for the coordinate action is precisely equal content. -/
theorem word_orbit_iff {I A : Type*} [Finite I] (v w : I → A) :
    let _ : MulAction (Equiv.Perm I) (I → A) := wordAction I A
    (MulAction.orbitRel (Equiv.Perm I) (I → A)).r v w ↔ content v = content w := by
  dsimp only
  let : MulAction (Equiv.Perm I) (I → A) := wordAction I A
  change (∃ p : Equiv.Perm I, w ∘ p.symm = v) ↔ _
  rw [eq_comm, content_eq_iff]
  exact ⟨fun ⟨p,h⟩ => ⟨p.symm,h⟩, fun ⟨p,h⟩ => ⟨p.symm,h⟩⟩

theorem count_eq_sum {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    count p = ∑ i : I, if p i then (1 : ℕ) else 0 := by
  classical
  simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- Count a letter after merging classes. -/
theorem content_comp {I B A : Type*} [Fintype I] [Fintype B] [DecidableEq A]
    (f : B → A) (v : I → B) (a : A) :
    content (f ∘ v) a = ∑ b, if f b = a then content v b else 0 := by
  classical
  simp only [content, count_eq_sum, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (v i)]
  · simp
  · intro b _ h; simp [Ne.symm h]
  · simp

theorem content_total {I B : Type*} [Fintype I] [Fintype B] (v : I → B) :
    ∑ b, content v b = Fintype.card I := by
  classical
  simp only [content, count_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- Erasing one position subtracts its one contribution to the content. -/
theorem content_delete {n : ℕ} {A : Type*} (w : Word A (n+1)) (j : Fin (n+1)) (a : A)
    [DecidableEq A] :
    content w a = (if w j = a then 1 else 0) + content (w ∘ j.succAbove) a := by
  classical
  simp only [content, count_eq_sum, Function.comp_apply]
  exact Fin.sum_univ_succAbove _ j

theorem content_cons {n : ℕ} {A : Type*} [DecidableEq A] (a b : A) (w : Word A n) :
    content (Fin.cons b w) a = (if b = a then 1 else 0) + content w a := by
  classical
  rw [content_delete (Fin.cons b w) 0 a]
  simp [Function.comp_def]

end Equipartitions
