/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Words.Basic
public import Mathlib.Combinatorics.HalesJewett

/-! # Ordinary variable words and mathlib's combinatorial lines and subspaces

Named variables specialize to independent directions in a combinatorial
subspace. A word with one occurring variable name specializes to a line.
The evaluation lemmas let clients transfer ordinary Hales–Jewett results
without changing representations.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions.VariableWord

variable {A F I : Type*}

/-- View an ordinary parameter word in which every direction occurs as a
mathlib combinatorial subspace. -/
def toSubspace (v : IndexedVariableWord A F I)
    (h : ∀ f, ∃ i, v i = Sum.inr f) : Combinatorics.Subspace F A I :=
  ⟨v, h⟩

/-- The parameter word of a mathlib combinatorial subspace. -/
def ofSubspace (s : Combinatorics.Subspace F A I) : IndexedVariableWord A F I :=
  s.idxFun

@[simp] theorem toSubspace_apply (v : IndexedVariableWord A F I)
    (h : ∀ f, ∃ i, v i = Sum.inr f) (x : F → A) :
    toSubspace v h x = eval (fun f y => y f) v x := rfl

@[simp] theorem ofSubspace_toSubspace (v : IndexedVariableWord A F I)
    (h : ∀ f, ∃ i, v i = Sum.inr f) : ofSubspace (toSubspace v h) = v := rfl

@[simp] theorem toSubspace_ofSubspace (s : Combinatorics.Subspace F A I) :
    toSubspace (ofSubspace s) s.proper = s := by cases s; rfl

/-- A variable word with the single variable `Unit`, occurring at least
once, determines an ordinary mathlib combinatorial line. -/
def toLine (v : IndexedVariableWord A Unit I) (h : ∃ i, v i = Sum.inr ()) :
    Combinatorics.Line A I where
  idxFun i := (v i).elim some (fun _ => none)
  proper := h.imp fun i hi => by simp [hi]

/-- Convert a mathlib combinatorial line to a one-variable word. -/
def ofLine (l : Combinatorics.Line A I) : IndexedVariableWord A Unit I :=
  fun i => (l.idxFun i).elim (.inr ()) .inl

@[simp] theorem toLine_apply (v : IndexedVariableWord A Unit I)
    (h : ∃ i, v i = Sum.inr ()) (x : A) :
    toLine v h x = eval (fun _ y => y) v x := by
  funext i
  cases hi : v i <;> simp [toLine, eval, hi, Combinatorics.Line.coe_apply]

@[simp] theorem ofLine_toLine (v : IndexedVariableWord A Unit I)
    (h : ∃ i, v i = Sum.inr ()) : ofLine (toLine v h) = v := by
  funext i
  cases hi : v i with
  | inl a => simp [ofLine, toLine, hi]
  | inr u => cases u; simp [ofLine, toLine, hi]

/-- A mathlib line has a variable position in its word representation. -/
theorem ofLine_hasVariable (l : Combinatorics.Line A I) :
    ∃ i, ofLine l i = Sum.inr () :=
  l.proper.imp fun i hi => by simp [ofLine, hi]

@[simp] theorem toLine_ofLine (l : Combinatorics.Line A I) :
    toLine (ofLine l) (ofLine_hasVariable l) = l := by
  ext i
  cases hi : l.idxFun i <;> simp [toLine, ofLine, hi]

end Equipartitions.VariableWord
