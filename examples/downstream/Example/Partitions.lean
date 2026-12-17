import Equipartitions.Homogeneous
import Equipartitions.Partitions.Mathlib

open Equipartitions

-- In a divisible finite class space the two partition interfaces agree.
example (f : Fin 12 → Fin 3) (hf : Function.Surjective f) :
    Uniform f ↔ (classMapPartition f).IsEquipartition := by
  apply uniform_iff_isEquipartition hf
  decide

example (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m) :
    ∃ N : ℕ, m < N ∧ m ∣ N ∧ ∀ χ : Word (Fin k) N → Bool,
      ∃ P : Word (Fin m) N, Rigid P ∧ Uniform P ∧
        ∀ F G : Word (Fin k) N, Rigid F → Rigid G →
          (∀ i j, P i = P j → F i = F j) →
          (∀ i j, P i = P j → G i = G j) →
          Uniform F → Uniform G → χ F = χ G :=
  homogeneousCoarsenings k m hk hm hkm Bool
