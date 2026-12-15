module

public import Equipartitions.Quantitative.Tagged

/-! # Exact tagged length operations

All lengths are specified before the coloring. The conclusion of composition
uses the product of the two supplied lengths, not a new product induction.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- Composition at fixed tagged lengths. The vector palette on inner blocks
records whether the outer symbol is a variable, and if so its formal name.
The original constants remain in A. -/
theorem TaggedAt.compose {X Y A B F H K I J C : Type*}
    [Nonempty A] [Fintype I] [Nonempty I] [Finite J] [Nonempty J]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X}
    {ε β : ℚ} (q : Y → B) (rep : B → Y)
    (hrep : ∀ y, R.r y (rep (q y)))
    (outer : TaggedAt (fun j x => q (f j x)) S β K I C)
    (inner : TaggedAt h R ε (K × I) J (((K × I) → Option F) → C)) :
    TaggedAt (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β*ε) K (I × J) C := by
  classical
  let retag (a : Option F) (b : A ⊕ H) : A ⊕ (H × F) :=
    b.elim Sum.inl (fun g => a.elim (Sum.inl (Classical.arbitrary A)) (fun j => Sum.inr (g,j)))
  intro χ
  obtain ⟨v,hv,hcv⟩ := inner (fun z names =>
    χ (fun k ij => retag (names (k,ij.1)) (z (k,ij.1) ij.2)))
  let outerColor (z : K → I → B ⊕ F) : C :=
    χ (fun k ij => (z k ij.1).elim
      (fun b => retag none (taggedEval h (v (k,ij.1)) (some (rep b)) ij.2))
      (fun j => retag (some j) (taggedEval h (v (k,ij.1)) none ij.2)))
  obtain ⟨u,hu,hcu⟩ := outer outerColor
  let w : K → IndexedVariableWord A (H × F) (I × J) :=
    fun k ij => composeBlock h rep (u k ij.1) (v (k,ij.1)) ij.2
  refine ⟨w,?_,?_⟩
  · intro k
    change density (fun ij : I × J => composeBlock h rep (u k ij.1) (v (k,ij.1)) ij.2) = β*ε
    rw [density_blocks (u k) (fun i => composeBlock h rep (u k i) (v (k,i))) ε 0]
    · rw [hu]; ring
    · intro i
      cases hi : u k i with
      | inl b => simp [composeBlock, Function.comp_def]
      | inr j => simp [composeBlock, density_map, hv]
  · let input (xs : K → Option X) (ki : K × I) : Option Y :=
      (u ki.1 ki.2).elim (fun b => some (rep b)) (fun j => (xs ki.1).map (f j))
    let input' (xs : K → Option X) (ki : K × I) : Option Y :=
      (u ki.1 ki.2).elim (fun b => some (rep b))
        (fun j => (xs ki.1).map (fun x => rep (q (f j x))))
    let names (xs : K → Option X) (ki : K × I) : Option F :=
      match xs ki.1, u ki.1 ki.2 with
      | none, .inr j => some j
      | _, _ => none
    have hrel (xs : K → Option X) (ki : K × I) :
        Option.Rel R.r (input xs ki) (input' xs ki) := by
      cases hu' : u ki.1 ki.2 with
      | inl b => simp [input,input',hu']
      | inr j =>
        cases hx : xs ki.1 with
        | none => simp [input,input',hu',hx]
        | some x => simpa [input,input',hu',hx] using Option.Rel.some (hrep (f j x))
    have lhs (xs : K → Option X) :
        (fun k => taggedEval (fun p : H × F => fun x => h p.1 (f p.2 x)) (w k) (xs k)) =
          (fun k ij => retag (names xs (k,ij.1))
            (taggedEval h (v (k,ij.1)) (input xs (k,ij.1)) ij.2)) := by
      funext k ij
      cases hx : xs k <;> cases hi : u k ij.1 <;> cases hj : v (k,ij.1) ij.2 <;>
        simp [w,composeBlock,taggedEval,eval,input,names,retag,hx,hi,hj]
    have rhs (xs : K → Option X) :
        outerColor (fun k => taggedEval (fun j x => q (f j x)) (u k) (xs k)) =
          χ (fun k ij => retag (names xs (k,ij.1))
            (taggedEval h (v (k,ij.1)) (input' xs (k,ij.1)) ij.2)) := by
      unfold outerColor
      congr 1
      funext k ij
      cases hx : xs k <;> cases hi : u k ij.1 <;>
        simp [taggedEval,eval,names,input',hx,hi]
    have bridge (xs : K → Option X) :
        χ (fun k => taggedEval (fun p : H × F => fun x => h p.1 (f p.2 x)) (w k) (xs k)) =
          outerColor (fun k => taggedEval (fun j x => q (f j x)) (u k) (xs k)) := by
      rw [lhs,rhs]
      exact congrFun (hcv (input xs) (input' xs) (hrel xs)) (names xs)
    intro xs ys hxy
    exact (bridge xs).trans ((hcu xs ys hxy).trans (bridge ys).symm)

end Equipartitions
