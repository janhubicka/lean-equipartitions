import Mathlib

/-!
# Finite words with named variables

A variable symbol is a name from `F`, not a function itself. The
interpretation can map two different names to the same function.
This is needed for the composition lemma of the manuscript.

These definitions are an initial, not yet compiler-checked interface.
-/

set_option autoImplicit false

namespace Equipartitions

universe u v w

abbrev Word (A : Type u) (n : ℕ) := Fin n → A

abbrev VariableWord (A : Type u) (F : Type v) (n : ℕ) :=
  Word (A ⊕ F) n

namespace VariableWord

variable {A : Type u} {F : Type v} {X : Type w} {n : ℕ}

/-- Interpret each named variable using the given family of maps. -/
def eval (family : F → X → A) (v : VariableWord A F n)
    (x : X) : Word A n :=
  fun i => Sum.elim id (fun f => family f x) (v i)

/-- The number of occurrences of a particular formal letter. -/
noncomputable def symbolCount (v : VariableWord A F n) (a : A ⊕ F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => v i = a)).card

/-- Variable positions are counted by their formal tags, even if
their interpretations are constant functions. -/
noncomputable def variableCount (v : VariableWord A F n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => ∃ f : F, v i = Sum.inr f)).card

/-- Rational variable density. The main results require positive length. -/
noncomputable def density (v : VariableWord A F n) : ℚ :=
  (variableCount v : ℚ) / (n : ℚ)

/-- The prescribed prefix consists entirely of constant letters. -/
def HasPrefix {k : ℕ} (v : VariableWord A F n) (z : Word A k) : Prop :=
  ∃ hk : k ≤ n, ∀ i : Fin k, v (Fin.castLE hk i) = Sum.inl (z i)

end VariableWord
end Equipartitions
