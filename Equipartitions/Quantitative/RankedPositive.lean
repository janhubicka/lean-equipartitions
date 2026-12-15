module

public import Equipartitions.Quantitative.Evaluation
public import Equipartitions.HalesJewett.Positive

/-! # Uniformly ranked positive-density proof

This follows the two inductions in Positive.lean. Instead of forgetting the
lengths at each insensitivity operation, it carries finite length certificates with explicit cardinality bounds.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- A common bound for all auxiliary finite alphabets, observer sets and
permutation groups at induction level n+2. -/
def rankScale (n : ℕ) : ℕ := ((n+2)^(n+2))^2 + (n+2)+10

def rankTransfer (n c : ℕ) : ℕ :=
  1+rankScale n*(c+2*rankScale n+5)

def rankIncrement (n c : ℕ) : ℕ :=
  2*rankTransfer n (rankTransfer n c) + rankScale n*(rankScale n+8) + 10*rankScale n+20

/-- Each letter collapse uses at most one increment. The final symmetric
group step uses one more orbit transfer and one composition. -/
def rankStep (n c : ℕ) : ℕ :=
  1+(n+2)*rankIncrement n c+rankTransfer n c+(n+2)+3

def rankBudget : ℕ → ℕ
  | 0 => 1
  | n+1 => rankStep n (rankBudget n)

def RankedRegularGood (G : Type) [Group G] (c : ℕ) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ RankedExpr (fun g x : G => g*x) ⊤ ε c

def RankedCoordinateGood (n c : ℕ) : Prop :=
  ∀ (A X : Type) [Fintype A] [Fintype X] [Nonempty X],
    Fintype.card A ≤ n → ∀ rows : X → Word A n, RearrangedRows rows →
      ∃ ε : ℚ, 0 < ε ∧ RankedExpr (fun j : Fin n => fun x => rows x j) ⊤ ε c

private theorem scale_base (n : ℕ) : n+2 ≤ rankScale n := by unfold rankScale; omega

private theorem scale_pow (n : ℕ) : (n+2)^(n+2) ≤ rankScale n := by
  have hp : 1 ≤ (n+2)^(n+2) := Nat.pow_pos (by omega)
  have hm := Nat.mul_le_mul_left ((n+2)^(n+2)) hp
  simp only [mul_one] at hm
  unfold rankScale
  rw [pow_two]
  omega

private theorem scale_perm (n : ℕ) : Fintype.card (Equiv.Perm (Fin (n+1))) ≤ rankScale n := by
  rw [Fintype.card_perm,Fintype.card_fin]
  exact ((Nat.factorial_le_pow (n+1)).trans
    ((Nat.pow_le_pow_left (by omega : n+1 ≤ n+2) _).trans (Nat.pow_le_pow_right (by omega) (by omega : n+1 ≤ n+2)))).trans (scale_pow n)

private theorem scale_word (n : ℕ) {A : Type} [Fintype A] (hA : Fintype.card A ≤ n+2) :
    Fintype.card (Word A (n+1)) ≤ (n+2)^(n+2) := by
  simp only [Word,Fintype.card_fun,Fintype.card_fin]
  exact (Nat.pow_le_pow_left hA _).trans (Nat.pow_le_pow_right (by omega) (by omega : n+1 ≤ n+2))

private theorem scale_pair (n : ℕ) {A : Type} [Fintype A] (hA : Fintype.card A ≤ n+2) :
    Fintype.card (Word A (n+1) × Word A (n+1)) ≤ rankScale n := by
  rw [Fintype.card_prod]
  have hw := scale_word n hA
  apply (Nat.mul_le_mul hw hw).trans
  unfold rankScale
  rw [pow_two]
  omega

private theorem rank_transfer_le (n c a p : ℕ) (ha : a ≤ rankScale n) (hp : p ≤ rankScale n) :
    1+a*(c+a+2+p+3) ≤ rankTransfer n c := by
  unfold rankTransfer
  exact Nat.add_le_add_left (Nat.mul_le_mul ha (by omega)) 1

theorem ranked_coordinate_step (n c : ℕ) (hsmall : RankedRegularGood (Equiv.Perm (Fin (n+1))) c) :
    RankedCoordinateGood (n+2) (1+(n+2)*rankIncrement n c) := by
  classical
  have hmain : ∀ t : ℕ, ∀ (A X : Type) [Fintype A] [Fintype X] [Nonempty X],
      Fintype.card A = t → t ≤ n+2 → ∀ rows : X → Word A (n+2), RearrangedRows rows →
      ∃ ε : ℚ, 0 < ε ∧ RankedExpr (fun j : Fin (n+2) => fun x => rows x j) ⊤ ε (1+t*rankIncrement n c) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro A X _ _ _ hcard ht rows hr
      let x₀ : X := Classical.choice inferInstance
      by_cases hconst : ∀ j : Fin (n+1), rows x₀ j.succ = rows x₀ 0
      · have hval (x : X) (j : Fin (n+2)) : rows x j = rows x₀ 0 := by
          obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 (hr x₀ x)
          rw [← congrFun hp j]
          change rows x₀ (p j) = rows x₀ 0
          exact Fin.cases (motive := fun l : Fin (n+2) => rows x₀ l = rows x₀ 0) rfl hconst (p j)
        exact ⟨1, by norm_num, (ranked_constant_name _ _ 0 (fun x y _ => (hval x 0).trans (hval y 0).symm)).mono (by omega)⟩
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
      obtain ⟨β, hβ, houter₀⟩ := ih (Fintype.card D) hdcard D X rfl (hdcard.le.trans ht)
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
      have hA : Fintype.card A ≤ n+2 := hcard ▸ ht
      have hw : Fintype.card W ≤ rankScale n := (scale_word n hA).trans (scale_pow n)
      have hy : Fintype.card Y ≤ rankScale n := scale_pair n hA
      have hp : Fintype.card P ≤ rankScale n := scale_perm n
      have hW : ∃ d, 0 < d ∧ RankedExpr (actionFamily P W) R₀ d (rankTransfer n c) := by
        refine ⟨_, by positivity, ((hreg.transfer (A:=W)).mono (rank_transfer_le n c _ _ hw hp)).mono_rel ?_⟩
        intro x y hxy
        exact (word_orbit_iff x y).2 hxy
      obtain ⟨d, hd, hW⟩ := hW
      have hprod := hW.product hW
        (fun p w => content_reindex w p.symm) (fun p w => content_reindex w p.symm)
        (· * ·) (fun p q w => mul_smul p q w) (· * ·) (fun p q w => mul_smul p q w)
      have hin := hprod.join (ranked_involution (Prod.swap : Y → Y) Prod.swap_swap)
        (fun b x y h => by cases b; exact h; exact ⟨h.2,h.1⟩)
      have hfac : (fun p : X × Fin (n+2) => Quotient.mk R (J p.2 p.1)).FactorsThrough
          (fun p : X × Fin (n+2) => q₀ (rows p.1 p.2)) := by
        intro p q he
        exact Quotient.sound (split_factor rows hr x₀ bpos p.1 q.1 p.2 q.2 (collapseLetter_eq hab he))
      let : Nonempty Y := ⟨J 0 x₀⟩
      let : Nonempty (Quotient R) := ⟨Quotient.mk R (J 0 x₀)⟩
      obtain ⟨ρ,hρ⟩ := (Function.factorsThrough_iff _).1 hfac
      have hout : RankedExpr (fun j x => Quotient.mk R (J j x)) ⊤ β (1+Fintype.card D*rankIncrement n c) :=
        houter₀.relabel id ρ id (fun j x => congrFun hρ (x,j)) (fun _ _ _ => trivial)
      have hcomp := hin.compose_quotient hout
      let H := ((P × P) × Bool) × Fin (n+2)
      let η (y : Y) : I ⊕ I → A := Sum.elim y.1 y.2
      let blocks (p : H) : IndexedVariableWord A (Fin (n+2)) (I ⊕ I) :=
        splitWord u' p.2 ∘ twoBlockPermutation I p.1
      let δ : ℚ := (n+2 : ℚ)/(2*(n+1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have he := hcomp.expand (h:=fun j x => rows x j) η blocks (fun p => (density_reindex _ _).trans (splitWord_density u' p.2)) (by
        intro p x
        simp only [blocks, eval_reindex, eval_splitWord]
        funext pos
        rcases p with ⟨⟨⟨p₁,p₂⟩,b'⟩,j⟩
        cases b' <;> cases pos <;> rfl)
      refine ⟨_, by positivity, he.mono ?_⟩
      have hpair := rank_transfer_le n (rankTransfer n c) _ _ hy hp
      have hinv : Fintype.card Y*(1+Fintype.card Y+2+Fintype.card Bool+3) ≤ rankScale n*(rankScale n+8) := by
        rw [Fintype.card_bool]
        exact Nat.mul_le_mul hy (by omega)
      have hrec : Fintype.card D*rankIncrement n c + rankIncrement n c ≤ t*rankIncrement n c := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hs := scale_base n
      simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,I] at *
      change _ ≤ 1+t*rankIncrement n c
      change 1+Fintype.card (W×W)*(rankTransfer n c+Fintype.card (W×W)+2+Fintype.card P+3) ≤ rankTransfer n (rankTransfer n c) at hpair
      change Fintype.card (W×W)*(1+Fintype.card (W×W)+2+2+3) ≤ rankScale n*(rankScale n+8) at hinv
      unfold rankIncrement at hrec ⊢
      omega
  intro A X _ _ _ hA rows hr
  obtain ⟨ε,hε,H⟩ := hmain (Fintype.card A) A X rfl hA rows hr
  exact ⟨ε,hε,H.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) 1)⟩

theorem ranked_symmetric_step (n c : ℕ) (hsmall : RankedRegularGood (Equiv.Perm (Fin (n+1))) c)
    (hcoord : RankedCoordinateGood (n+2) (1+(n+2)*rankIncrement n c)) : RankedRegularGood (Equiv.Perm (Fin (n+2))) (rankStep n c) := by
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
  obtain ⟨β, hβ, houter⟩ := hcoord I P (by simp [I]) rows hr
  let f (i : Fin (n+2)) (p : P) : P := Equiv.swap (e i) none * p
  have hq (i : Fin (n+2)) (p : P) : q (f i p) = rows p i := by
    change p.symm ((Equiv.swap (e i) none).symm none) = p.symm (e i)
    simp [Equiv.symm_swap]
  have houter' : RankedExpr (fun i p => q (f i p)) ⊤ β (1+(n+2)*rankIncrement n c) :=
    houter.relabel id id id (fun i x => hq i x) (fun _ _ _ => trivial)
  obtain ⟨ε,hε,hreg⟩ := hsmall
  have hP : Fintype.card P ≤ rankScale n := by
    rw [Fintype.card_perm]
    simp only [I,Fintype.card_option,Fintype.card_fin]
    exact (Nat.factorial_le_pow (n+2)).trans (scale_pow n)
  have hQ : Fintype.card Q ≤ rankScale n := scale_perm n
  have hin := (hreg.transfer (A := P)).mono (rank_transfer_le n c _ _ hP hQ)
  have hc := hin.compose q rep hrep houter'
  have hp : RankedExpr (fun p x : P => p*x) ⊤ _ (1+(n+2)*rankIncrement n c+rankTransfer n c+Fintype.card (Fin (n+2))+3) :=
    hc.mono_family (fun u => ⟨φ u.1 * Equiv.swap (e u.2) none, by funext x; exact mul_assoc _ _ _⟩)
  let em := e.permCongrHom.symm
  refine ⟨_, by positivity, (hp.relabel (f' := fun g x : Equiv.Perm (Fin (n+2)) => g*x) em.symm em em (fun p x => by
    rw [map_mul, em.apply_symm_apply]) (fun _ _ _ => trivial)).mono ?_⟩
  simp [rankStep]

theorem ranked_coordinate_and_symmetric (n : ℕ) :
    RankedCoordinateGood (n+1) (rankBudget n) ∧ RankedRegularGood (Equiv.Perm (Fin (n+1))) (rankBudget n) := by
  induction n with
  | zero =>
      let : Subsingleton (Fin (0+1)) := ⟨fun a b => Fin.ext (by omega)⟩
      let : Subsingleton (Equiv.Perm (Fin (0+1))) := ⟨fun p q => Equiv.ext (fun _ => Subsingleton.elim _ _)⟩
      constructor
      · intro A X _ _ _ _ rows hr
        refine ⟨1, by norm_num, ranked_constant_name _ _ 0 (fun x y _ => ?_)⟩
        obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 (hr x y)
        have h : p 0 = 0 := Subsingleton.elim _ _
        simpa only [Function.comp_apply,h] using congrFun hp 0
      · exact ⟨1, by norm_num, ranked_constant_name _ _ 1 (fun _ _ _ => Subsingleton.elim _ _)⟩
  | succ n ih =>
      have hA := ranked_coordinate_step n (rankBudget n) ih.2
      refine ⟨?_, ranked_symmetric_step n (rankBudget n) ih.2 hA⟩
      intro A X _ _ _ hcard rows hr
      obtain ⟨ε,hε,H⟩ := hA A X hcard rows hr
      exact ⟨ε,hε,H.mono (by simp only [rankBudget,rankStep]; omega)⟩

theorem ranked_regular_good (G : Type) [Group G] [Fintype G] :
    RankedRegularGood G (rankBudget (Fintype.card G-1)) := by
  classical
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=G)).ne'
  let e : G ≃ Fin (n+1) := (Fintype.equivFin G).trans (finCongr hn)
  let rows (x : G) : Word G (n+1) := fun i => e.symm i * x
  have hr : RearrangedRows rows := by
    intro x y
    have hx : rows x = id ∘ ((e.symm).trans (Equiv.mulRight x)) := rfl
    have hy : rows y = id ∘ ((e.symm).trans (Equiv.mulRight y)) := rfl
    rw [hx,hy,content_reindex,content_reindex]
  obtain ⟨ε,hε,H⟩ := (ranked_coordinate_and_symmetric n).1 G G hn.le rows hr
  refine ⟨ε,hε,?_⟩
  rw [hn,Nat.succ_sub_one]
  exact H.relabel id id e.symm (fun i x => rfl) (fun _ _ _ => trivial)

end Equipartitions
