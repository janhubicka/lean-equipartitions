/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Words.Basic

/-!
# Insensitivity and the prescribed-density theorem

These are the transparent statement interfaces. The complete theorem
`prescribedDensity` is proved in `HalesJewett.PrescribedDensity` without
additional assumptions on the action.
-/

@[expose] public section

set_option autoImplicit false

namespace Equipartitions

universe u v w

/-- The one-word form of insensitivity, with length independent of the coloring. -/
def OneWordInsensitive {X : Type u} {A : Type v} {F : Type w}
    (family : F → X → A) (R : Setoid X) (ε : ℚ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧
  ∀ ℓ : ℕ, 0 < ℓ →
    ∃ N : ℕ, 0 < N ∧
      ∀ χ : Word A N → Fin ℓ,
        ∃ v : VariableWord A F N,
          VariableWord.density v = ε ∧
          ∀ x y : X, R.r x y →
            χ (VariableWord.eval family v x) =
            χ (VariableWord.eval family v y)

/-- Definition of insensitivity, including the simultaneous product
version in the manuscript. The witness length is chosen before the coloring. -/
def Insensitive {X : Type u} {A : Type v} {F : Type w}
    (family : F → X → A) (R : Setoid X) (ε : ℚ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧
  ∀ k ℓ : ℕ, 0 < k → 0 < ℓ →
    ∃ N : ℕ, 0 < N ∧
      ∀ χ : (Fin k → Word A N) → Fin ℓ,
        ∃ vs : Fin k → VariableWord A F N,
          (∀ i, VariableWord.density (vs i) = ε) ∧
          ∀ xs ys : Fin k → X, (∀ i, R.r (xs i) (ys i)) →
            χ (fun i => VariableWord.eval family (vs i) (xs i)) =
            χ (fun i => VariableWord.eval family (vs i) (ys i))

/-- Goodness of a named family at some strictly positive fixed density. -/
def Good {X : Type u} {A : Type v} {F : Type w}
    (family : F → X → A) : Prop :=
  ∃ ε : ℚ, Insensitive family (⊤ : Setoid X) ε

/-- The named maps of a group action. Distinct group labels remain distinct
formal variable symbols even for a nonfaithful action. -/
def actionFamily (G : Type u) (A : Type v) [Group G] [MulAction G A] :
    G → A → A :=
  fun g a => g • a

/-- Goodness of a group action is insensitivity on its actual orbits. -/
def GoodAction (G : Type u) (A : Type v) [Group G] [MulAction G A] : Prop :=
  ∃ ε : ℚ, Insensitive (actionFamily G A) (MulAction.orbitRel G A) ε

/-- Exact statement contract for Theorem 1, including the constant prefix,
equal frequencies of all formal group symbols, and equal frequencies of
constant letters for every action.

This proposition has no faithfulness or transitivity hypothesis.
-/
def PrescribedDensity (G : Type u) (A : Type v)
    [Group G] [MulAction G A] [Fintype G] [Fintype A] [Nonempty A] : Prop :=
  ∀ α : ℚ, 0 < α → α < 1 →
  ∀ ℓ k : ℕ, 0 < ℓ →
    ∃ N : ℕ, k < N ∧
      ∀ (χ : Word A N → Fin ℓ) (z : Word A k),
        ∃ v : VariableWord A G N,
          VariableWord.HasPrefix v z ∧
          VariableWord.density v = α ∧
          (∀ x y : A, (MulAction.orbitRel G A).r x y →
            χ (VariableWord.eval (actionFamily G A) v x) =
            χ (VariableWord.eval (actionFamily G A) v y)) ∧
          (∀ g : G, (VariableWord.symbolCount v (Sum.inr g) : ℚ) =
            α * (N : ℚ) / (Fintype.card G : ℚ)) ∧
          (∀ a : A, (VariableWord.symbolCount v (Sum.inl a) : ℚ) =
              (1 - α) * (N : ℚ) / (Fintype.card A : ℚ))

end Equipartitions
