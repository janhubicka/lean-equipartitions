/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Partitions.Rigid
public import Equipartitions.Partitions.Uniform
public import Mathlib.Order.Partition.Equipartition

/-! # Class maps and mathlib finite partitions

The paper uses equal-sized classes, whereas `Finpartition.IsEquipartition`
allows sizes differing by one. For a surjection whose number of labels
divides the domain size the predicates coincide.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions

open Finset

variable {I B : Type*} [Fintype I] [DecidableEq I]

/-- The finite partition into the fibres of a class map. -/
noncomputable def classMapPartition (f : I → B) : Finpartition (univ : Finset I) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker f)

@[simp] theorem mem_classMapPartition_part (f : I → B) (i j : I) :
    j ∈ (classMapPartition f).part i ↔ f i = f j := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- The size of the part containing a point is the size of its fibre. -/
theorem classMapPartition_part_card (f : I → B) (i : I) :
    ((classMapPartition f).part i).card = content f (f i) := by
  classical
  have he : (classMapPartition f).part i = univ.filter (fun j => f j = f i) := by
    ext j
    simp [eq_comm]
  rw [he]
  simp [content, count, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A uniform class map gives an equipartition in mathlib's sense. -/
theorem Uniform.isEquipartition {f : I → B} (hf : Uniform f) :
    (classMapPartition f).IsEquipartition := by
  intro p q hp hq
  obtain ⟨i, _, rfl⟩ := (classMapPartition f).part_surjOn hp
  obtain ⟨j, _, rfl⟩ := (classMapPartition f).part_surjOn hq
  rw [classMapPartition_part_card, classMapPartition_part_card, hf (f i) (f j)]
  omega

/-- The parts of the partition of a surjection are indexed by its labels. -/
noncomputable def classMapPartitionPartsEquiv (f : I → B) (hf : Function.Surjective f) :
    B ≃ (classMapPartition f).parts := by
  classical
  let P := classMapPartition f
  let g (b : B) : P.parts := ⟨P.part (hf b).choose, P.part_mem.mpr (mem_univ _)⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro b c h
    have e : P.part (hf b).choose = P.part (hf c).choose := congrArg Subtype.val h
    have hm : (hf c).choose ∈ P.part (hf b).choose := e.symm ▸ P.mem_part (mem_univ _)
    have hbc : f (hf b).choose = f (hf c).choose :=
      (mem_classMapPartition_part f _ _).mp hm
    simpa [(hf b).choose_spec, (hf c).choose_spec] using hbc
  · intro p
    obtain ⟨i, _, hi⟩ := P.part_surjOn p.property
    refine ⟨f i, Subtype.ext ?_⟩
    change P.part (hf (f i)).choose = p.val
    rw [← hi]
    apply P.part_eq_of_mem (P.part_mem.mpr (mem_univ _))
    exact (mem_classMapPartition_part f _ _).mpr (hf (f i)).choose_spec.symm

/-- A surjective class map has as many parts as labels. -/
theorem classMapPartition_parts_card [Fintype B] (f : I → B)
    (hf : Function.Surjective f) :
    (classMapPartition f).parts.card = Fintype.card B := by
  classical
  simpa using (Fintype.card_congr (classMapPartitionPartsEquiv f hf)).symm

/-- Under divisibility, mathlib's almost-equal equipartition notion implies
exact uniformity of the surjective class map. -/
theorem uniform_iff_isEquipartition [Fintype B] {f : I → B}
    (hf : Function.Surjective f) (hd : Fintype.card B ∣ Fintype.card I) :
    Uniform f ↔ (classMapPartition f).IsEquipartition := by
  classical
  refine ⟨Uniform.isEquipartition, ?_⟩
  intro h
  let P := classMapPartition f
  have hd' : (P.parts.card ∣ (univ : Finset I).card) := by
    simpa [P, classMapPartition_parts_card f hf] using hd
  have hz : (P.parts.filter (fun p => p.card = (univ : Finset I).card / P.parts.card + 1)).card = 0 := by
    exact h.card_large_parts_eq_mod.trans (Nat.mod_eq_zero_of_dvd hd')
  have he (p : Finset I) (hp : p ∈ P.parts) : p.card = (univ : Finset I).card / P.parts.card := by
    rcases h.card_parts_eq_average hp with hsmall | hlarge
    · exact hsmall
    · have hmem : p ∈ P.parts.filter (fun p => p.card = (univ : Finset I).card / P.parts.card + 1) :=
        mem_filter.mpr ⟨hp, hlarge⟩
      rw [Finset.card_eq_zero.mp hz] at hmem
      simp at hmem
  intro b c
  obtain ⟨i, rfl⟩ := hf b
  obtain ⟨j, rfl⟩ := hf c
  rw [← classMapPartition_part_card, ← classMapPartition_part_card,
    he _ (P.part_mem.mpr (mem_univ i)), he _ (P.part_mem.mpr (mem_univ j))]

end Equipartitions
