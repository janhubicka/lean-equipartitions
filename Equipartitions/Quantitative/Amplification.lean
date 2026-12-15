module

public import Equipartitions.Quantitative.Composition

/-! # Exact tagged amplification

The fixed observer at the additional input is what allows amplification to
compose witness lengths directly. No new rectangular-product induction is
needed at each amplification step.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- A positive-density word contains at least one formal variable. -/
theorem exists_variable_of_density_pos {A F I : Type*}
    (w : IndexedVariableWord A F I) (h : 0 < density w) :
    ∃ i, isVariable (w i) := by
  by_contra! h'
  have hz : variableCount w = 0 := by
    unfold variableCount
    rw [count.eq_of_iff (q := fun _ => False) (fun i => iff_false_intro (h' i))]
    simp
  simp [density,hz] at h

/-- Exact tagged version of amplification, on arbitrary rectangular
positions and an arbitrary simultaneous collection of words. The inner
palette records one of the 2|G| substitutions for every inner block. -/
theorem TaggedAt.amplify {G K I J C : Type*} [Group G]
    [Fintype I] [Nonempty I] [Finite J] [Nonempty J] {ε β : ℚ}
    (hβ : 0 < β)
    (outer : TaggedAt (fun g x : G => g*x) ⊤ β K I C)
    (inner : TaggedAt (fun g x : G => g*x) ⊤ ε
      (K × I) J (((K × I) → G ⊕ G) → C)) :
    TaggedAt (fun g x : G => g*x) ⊤ (β+(1-β)*ε) K (I × J) C := by
  classical
  intro χ
  obtain ⟨v,hv,hcv⟩ := inner (fun z names =>
    χ (fun k ij => amplifyLetter (names (k,ij.1)) (z (k,ij.1) ij.2)))
  let obs (w : I → G ⊕ G) : Option G :=
    if ∃ i, isVariable (w i) then none else some 1
  let outerColor (z : K → I → G ⊕ G) : C :=
    χ (fun k ij => amplifyLetter (z k ij.1) (taggedEval (fun g x : G => g*x)
      (v (k,ij.1)) (obs (z k)) ij.2))
  obtain ⟨u,hu,hcu⟩ := outer outerColor
  let w : K → IndexedVariableWord G G (I × J) :=
    fun k ij => amplifyLetter (u k ij.1) (v (k,ij.1) ij.2)
  refine ⟨w,?_,?_⟩
  · intro k
    change density (fun ij : I × J => amplifyLetter (u k ij.1) (v (k,ij.1) ij.2)) = _
    rw [density_blocks (u k) (fun i j => amplifyLetter (u k i) (v (k,i) j)) 1 ε]
    · rw [hu]; ring
    · intro i
      cases hi : u k i with
      | inl g =>
        have e : (fun j => amplifyLetter (.inl g) (v (k,i) j)) =
            Sum.map (· * g) id ∘ v (k,i) := by
          funext j
          cases hj : v (k,i) j <;> simp [amplifyLetter,hj]
        simp only [isVariable_inl, ite_false]
        rw [e,density_map,hv]
      | inr g =>
        have e : (fun j => amplifyLetter (.inr g) (v (k,i) j)) =
            (fun j => Sum.inr ((v (k,i) j).elim (· * g) id)) := by
          funext j
          cases v (k,i) j <;> simp [amplifyLetter]
        simp only [isVariable_inr, ite_true]
        rw [e,density_variables]
  · let obs₁ (xs : K → Option G) (ki : K × I) : Option G :=
      (xs ki.1).map (fun x => x * (evalLetter (u ki.1 ki.2) x)⁻¹)
    let obs₂ (xs : K → Option G) (ki : K × I) : Option G :=
      (xs ki.1).map (fun _ => 1)
    let names (xs : K → Option G) (ki : K × I) : G ⊕ G :=
      taggedEval (fun g x : G => g*x) (u ki.1) (xs ki.1) ki.2
    have hrel (xs : K → Option G) (ki : K × I) :
        Option.Rel ((⊤ : Setoid G).r) (obs₁ xs ki) (obs₂ xs ki) := by
      cases hx : xs ki.1 <;> simp [obs₁,obs₂,hx]
    have lhs (xs : K → Option G) :
        (fun k => taggedEval (fun g x : G => g*x) (w k) (xs k)) =
          (fun k ij => amplifyLetter (names xs (k,ij.1))
            (taggedEval (fun g x : G => g*x) (v (k,ij.1)) (obs₁ xs (k,ij.1)) ij.2)) := by
      funext k ij
      cases hx : xs k with
      | none => simp [w,names,obs₁,hx]
      | some x =>
        simp only [hx,names,obs₁,taggedEval_some,Option.map_some,Function.comp_apply]
        change Sum.inl (evalLetter (amplifyLetter (u k ij.1) (v (k,ij.1) ij.2)) x) =
          amplifyLetter (.inl (evalLetter (u k ij.1) x))
            (.inl (evalLetter (v (k,ij.1) ij.2) (x * (evalLetter (u k ij.1) x)⁻¹)))
        rw [amplifyLetter_eval]
        rfl
    have rhs (xs : K → Option G) :
        outerColor (fun k => taggedEval (fun g x : G => g*x) (u k) (xs k)) =
          χ (fun k ij => amplifyLetter (names xs (k,ij.1))
            (taggedEval (fun g x : G => g*x) (v (k,ij.1)) (obs₂ xs (k,ij.1)) ij.2)) := by
      unfold outerColor
      congr 1
      funext k ij
      cases hx : xs k with
      | none =>
        have hvar : ∃ i, isVariable (u k i) :=
          exists_variable_of_density_pos _ (by rw [hu]; exact hβ)
        simp [names,obs,obs₂,hx,hvar]
      | some x =>
        simp [names,obs,obs₂,hx]
    have bridge (xs : K → Option G) :
        χ (fun k => taggedEval (fun g x : G => g*x) (w k) (xs k)) =
          outerColor (fun k => taggedEval (fun g x : G => g*x) (u k) (xs k)) := by
      rw [lhs,rhs]
      exact congrFun (hcv (obs₁ xs) (obs₂ xs) (hrel xs)) (names xs)
    intro xs ys hxy
    exact (bridge xs).trans ((hcu xs ys hxy).trans (bridge ys).symm)

end Equipartitions
