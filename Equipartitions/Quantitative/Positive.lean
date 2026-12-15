module

public import Equipartitions.Quantitative.Actions
public import Equipartitions.HalesJewett.Positive

/-! # Quantitative positive-density proof

This follows the two inductions in Positive.lean. Instead of forgetting the
lengths at each insensitivity operation, it carries finite length certificates.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

def QuantitativeRegularGood (G : Type) [Group G] : Prop :=
  QuantitativeGood (fun g x : G => g*x) ⊤

def QuantitativeCoordinateGood (n : ℕ) : Prop :=
  ∀ (A X : Type) [Fintype A] [Fintype X] [Nonempty X],
    ∀ rows : X → Word A n, RearrangedRows rows →
      QuantitativeGood (fun j : Fin n => fun x => rows x j) ⊤

theorem quantitative_coordinate_step (n : ℕ) (hsmall : QuantitativeRegularGood (Equiv.Perm (Fin (n+1)))) :
    QuantitativeCoordinateGood (n+2) := by
  classical
  have hmain : ∀ t : ℕ, ∀ (A X : Type) [Fintype A] [Fintype X] [Nonempty X],
      Fintype.card A = t → ∀ rows : X → Word A (n+2), RearrangedRows rows →
      QuantitativeGood (fun j : Fin (n+2) => fun x => rows x j) ⊤ := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro A X _ _ _ hcard rows hr
      let x₀ : X := Classical.choice inferInstance
      by_cases hconst : ∀ j : Fin (n+1), rows x₀ j.succ = rows x₀ 0
      · have hval (x : X) (j : Fin (n+2)) : rows x j = rows x₀ 0 := by
          obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 (hr x₀ x)
          rw [← congrFun hp j]
          change rows x₀ (p j) = rows x₀ 0
          exact Fin.cases (motive := fun l : Fin (n+2) => rows x₀ l = rows x₀ 0) rfl hconst (p j)
        exact ⟨1, by norm_num, lengthExpr_constant_name _ _ 0 (fun x y _ => (hval x 0).trans (hval y 0).symm)⟩
      push Not at hconst
      obtain ⟨bpos, hbpos⟩ := hconst
      let a := rows x₀ 0
      let b := rows x₀ bpos.succ
      have hab : a ≠ b := Ne.symm hbpos
      let u' : Word A n := rows x₀ ∘ Fin.succ ∘ bpos.succAbove
      let D := {y : A // y ≠ b}
      let q₀ : A → D := collapseLetter a b hab
      have hdcard : Fintype.card D < t := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := b) (by simp)
      obtain ⟨β, hβ, houter₀⟩ := ih (Fintype.card D) hdcard D X rfl
        (fun x => q₀ ∘ rows x) (hr.map q₀)
      let I := Fin (n+1)
      let P := Equiv.Perm I
      let W := Word A (n+1)
      let Y := W × W
      let _ : MulAction P W := wordAction I A
      let R₀ : Setoid W := Setoid.ker content
      let R : Setoid Y := R₀.prod R₀ ⊔ involutionRel Prod.swap Prod.swap_swap
      let J (j : Fin (n+2)) (x : X) : Y := (rows x ∘ j.succAbove, Fin.cons (rows x j) u')
      let : Nonempty A := ⟨rows x₀ 0⟩
      let : Nonempty W := ⟨rows x₀ ∘ (0 : Fin (n+2)).succAbove⟩
      obtain ⟨ε, hε, hreg⟩ := hsmall
      have hW : ∃ d, 0 < d ∧ HasLengthExpr (actionFamily P W) R₀ d := by
        refine ⟨_, by positivity, (hreg.transfer (A:=W)).mono_rel ?_⟩
        intro x y hxy
        exact (word_orbit_iff x y).2 hxy
      obtain ⟨d, hd, hW⟩ := hW
      have hp := hW.product hW
        (fun p w => content_reindex w p.symm) (fun p w => content_reindex w p.symm)
        (· * ·) (fun p q w => mul_smul p q w) (· * ·) (fun p q w => mul_smul p q w)
      have hin := hp.join (lengthExpr_involution (Prod.swap : Y → Y) Prod.swap_swap)
        (fun b x y h => by cases b; exact h; exact ⟨h.2,h.1⟩)
      have hfac : (fun p : X × Fin (n+2) => Quotient.mk R (J p.2 p.1)).FactorsThrough
          (fun p : X × Fin (n+2) => q₀ (rows p.1 p.2)) := by
        intro p q he
        exact Quotient.sound (split_factor rows hr x₀ bpos p.1 q.1 p.2 q.2 (collapseLetter_eq hab he))
      let : Nonempty Y := ⟨J 0 x₀⟩
      let : Nonempty (Quotient R) := ⟨Quotient.mk R (J 0 x₀)⟩
      obtain ⟨ρ,hρ⟩ := (Function.factorsThrough_iff _).1 hfac
      have hout : HasLengthExpr (fun j x => Quotient.mk R (J j x)) ⊤ β :=
        houter₀.relabel id ρ id (fun j x => congrFun hρ (x,j)) (fun _ _ _ => trivial)
      have hcomp := hin.compose_quotient hout
      let H := ((P × P) × Bool) × Fin (n+2)
      let η (y : Y) : I ⊕ I → A := Sum.elim y.1 y.2
      let blocks (p : H) : IndexedVariableWord A (Fin (n+2)) (I ⊕ I) :=
        splitWord u' p.2 ∘ twoBlockPermutation I p.1
      let δ : ℚ := (n+2 : ℚ)/(2*(n+1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      refine ⟨_, by positivity, hcomp.expand η blocks (fun p => (density_reindex _ _).trans (splitWord_density u' p.2)) ?_⟩
      intro p x
      simp only [blocks, eval_reindex, eval_splitWord]
      funext pos
      rcases p with ⟨⟨⟨p₁,p₂⟩,b'⟩,j⟩
      cases b' <;> cases pos <;> rfl
  intro A X _ _ _ rows hr
  exact hmain (Fintype.card A) A X rfl rows hr

theorem quantitative_symmetric_step (n : ℕ) (hsmall : QuantitativeRegularGood (Equiv.Perm (Fin (n+1))))
    (hcoord : QuantitativeCoordinateGood (n+2)) : QuantitativeRegularGood (Equiv.Perm (Fin (n+2))) := by
  classical
  let I := Option (Fin (n+1))
  let P := Equiv.Perm I
  let Q := Equiv.Perm (Fin (n+1))
  let φ : Q →* P := optionPermHom _
  let _ : MulAction Q P := MulAction.compHom P φ
  let R := MulAction.orbitRel Q P
  let q (p : P) : I := p.symm none
  let rep (i : I) : P := Equiv.swap i none
  have hrep (p : P) : R.r p (rep (q p)) := by
    let τ : P := p * (rep (q p))⁻¹
    have ht : τ none = none := by
      change p ((Equiv.swap (p.symm none) none).symm none) = none
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
      exact p.apply_symm_apply _
    have hm : φ (Equiv.removeNone τ) = τ := by
      change (Equiv.removeNone τ).optionCongr = τ
      rw [map_equiv_removeNone, ht]
      simp [Equiv.Perm.one_def]
    refine ⟨Equiv.removeNone τ, ?_⟩
    change φ (Equiv.removeNone τ) * rep (q p) = p
    rw [hm]
    change (p * (rep (q p))⁻¹) * rep (q p) = p
    rw [mul_assoc, inv_mul_cancel, mul_one]
  let e : Fin (n+2) ≃ I := finSuccEquiv _
  let rows (p : P) : Word I (n+2) := p.symm ∘ e
  have hr : RearrangedRows rows := by
    intro p p'
    let ep := e.trans p.symm
    let ep' := e.trans p'.symm
    exact (content_eq_iff _ _).2 ⟨ep'.trans ep.symm, by funext i; exact ep.apply_symm_apply (ep' i)⟩
  obtain ⟨β, hβ, houter⟩ := hcoord I P rows hr
  let f (i : Fin (n+2)) (p : P) : P := Equiv.swap (e i) none * p
  have hq (i : Fin (n+2)) (p : P) : q (f i p) = rows p i := by
    change p.symm ((Equiv.swap (e i) none).symm none) = p.symm (e i)
    simp [Equiv.symm_swap]
  have houter' : HasLengthExpr (fun i p => q (f i p)) ⊤ β :=
    houter.relabel id id id (fun i x => hq i x) (fun _ _ _ => trivial)
  obtain ⟨ε,hε,hreg⟩ := hsmall
  have hin := hreg.transfer (A := P)
  have hc := hin.compose q rep hrep houter'
  have hp : HasLengthExpr (fun p x : P => p*x) ⊤ _ :=
    hc.mono_family (fun u => ⟨φ u.1 * Equiv.swap (e u.2) none, by funext x; exact mul_assoc _ _ _⟩)
  let em := e.permCongrHom.symm
  exact ⟨_, by positivity, (hp.relabel (f' := fun g x : Equiv.Perm (Fin (n+2)) => g*x) em.symm em em (fun p x => by
    rw [map_mul, em.apply_symm_apply]) (fun _ _ _ => trivial))⟩

theorem quantitative_coordinate_and_symmetric (n : ℕ) :
    QuantitativeCoordinateGood (n+1) ∧ QuantitativeRegularGood (Equiv.Perm (Fin (n+1))) := by
  induction n with
  | zero =>
      let : Subsingleton (Fin (0+1)) := ⟨fun a b => Fin.ext (by omega)⟩
      let : Subsingleton (Equiv.Perm (Fin (0+1))) := ⟨fun p q => Equiv.ext (fun _ => Subsingleton.elim _ _)⟩
      constructor
      · intro A X _ _ _ rows hr
        refine ⟨1, by norm_num, lengthExpr_constant_name _ _ 0 (fun x y _ => ?_)⟩
        obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 (hr x y)
        have h : p 0 = 0 := Subsingleton.elim _ _
        simpa only [Function.comp_apply,h] using congrFun hp 0
      · exact ⟨1, by norm_num, lengthExpr_constant_name _ _ 1 (fun _ _ _ => Subsingleton.elim _ _)⟩
  | succ n ih =>
      have hA := quantitative_coordinate_step n ih.2
      exact ⟨hA, quantitative_symmetric_step n ih.2 hA⟩

/-- Coordinate projection certificate for arbitrary finite index type. -/
theorem quantitative_coordinate_good {A X I : Type} [Fintype A] [Fintype X]
    [Fintype I] [Nonempty X] [Nonempty I] (rows : X → I → A)
    (hr : RearrangedRows rows) : QuantitativeGood (fun j : I => fun x => rows x j) ⊤ := by
  classical
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=I)).ne'
  let e : I ≃ Fin (n+1) := (Fintype.equivFin I).trans (finCongr hn)
  let r (x : X) : Word A (n+1) := rows x ∘ e.symm
  have hrow : RearrangedRows r := by
    intro x y
    simp only [r,content_reindex]
    exact hr x y
  obtain ⟨ε,hε,H⟩ := (quantitative_coordinate_and_symmetric n).1 A X r hrow
  exact ⟨ε,hε,H.relabel id id e.symm (fun j x => by simp [r]) (fun _ _ _ => trivial)⟩

/-- Each fixed finite group admits a positive-density primitive-recursive
tagged witness bound. This asserts neither a uniform expression size bound
over all groups, nor a Grzegorczyk-class bound. -/
theorem quantitative_regular_good (G : Type) [Group G] [Fintype G] :
    QuantitativeRegularGood G := by
  let rows (x : G) (i : G) := i*x
  have hr : RearrangedRows rows := by
    intro x y
    have h : rows x = id ∘ Equiv.mulRight x := rfl
    rw [h,content_reindex]
    rw [show rows y = id ∘ Equiv.mulRight y from rfl,content_reindex]
  exact quantitative_coordinate_good rows hr

theorem regular_primrec_tagged_bound (G : Type) [Group G] [Fintype G] :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 ∧ ∃ B : ℕ → ℕ, Primrec B ∧
      TaggedBound (fun g x : G => g*x) ⊤ ε B := by
  obtain ⟨ε,hε,H⟩ := quantitative_regular_good G
  exact ⟨ε,hε,H.density_le_one,H.primrec_bound⟩

end Equipartitions
