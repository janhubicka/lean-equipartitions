import Equipartitions.HalesJewett.PrescribedDensity
import Equipartitions.Words.Mathlib

open Equipartitions

-- Natural permutation action, without any faithfulness assumption in the theorem.
example : PrescribedDensity (Equiv.Perm (Fin 2)) (Fin 2) :=
  prescribedDensity _ _

-- The ordinary line interface is compatible with mathlib's evaluation.
example (l : Combinatorics.Line Bool (Fin 5)) (x : Bool) :
    VariableWord.eval (fun _ y => y) (VariableWord.ofLine l) x = l x := by
  rw [← VariableWord.toLine_apply _ (VariableWord.ofLine_hasVariable l)]
  simp

#check prescribedDensity_finite_colors
#check Insensitive.compose_quotient
#check Insensitive.transfer
#check Insensitive.amplify
