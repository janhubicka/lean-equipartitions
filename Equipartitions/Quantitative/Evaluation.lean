module

public import Equipartitions.Quantitative.RankedActions
public import Mathlib.Order.Iterate

/-! # Uniform evaluation of ranked certificates

One fixed monotone primitive-recursive step dominates all local arithmetic
of the expression evaluator. A rank bounds the number of such steps.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- Monotonicity of the binary tagged bound. The zero palette is harmless:
its budget is one. For positive palettes both the base and exponent
in each power increase, and every iteration is inflationary. -/
theorem binaryTaggedBudget_mono : Monotone binaryTaggedBudget := by
  intro s t hst
  let f (z m : ℕ) := m * 2^((z^(3^z))^(4^(z*m))+1)
  have he (z m : ℕ) : m ≤ f z m := Nat.le_mul_of_pos_right _ (by positivity)
  have hcount {i j : ℕ} (h : i ≤ j) :
      (f t)^[i] 1 ≤ (f t)^[j] 1 :=
    Function.monotone_iterate_of_id_le (f:=f t) (he t) h 1
  change (f s)^[s] 1 ≤ (f t)^[t] 1
  by_cases hs : s = 0
  · subst s
    exact hcount (Nat.zero_le t)
  have hspos : 1 ≤ s := by omega
  have htpos : 1 ≤ t := hspos.trans hst
  have hp : s^(3^s) ≤ t^(3^t) :=
    (Nat.pow_le_pow_left hst _).trans (Nat.pow_le_pow_right htpos (Nat.pow_le_pow_right (by decide) hst))
  have hP : 1 ≤ t^(3^t) := Nat.pow_pos htpos
  have hf {m m' : ℕ} (hm : m ≤ m') : f s m ≤ f t m' := by
    have hh := Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.mul_le_mul hst hm)
    have hpp := (Nat.pow_le_pow_left hp (4^(s*m))).trans (Nat.pow_le_pow_right hP hh)
    exact Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hpp 1))
  have hsame (n : ℕ) : (f s)^[n] 1 ≤ (f t)^[n] 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hf ih
  exact (hsame s).trans (hcount hst)

/-- One numerical step. Apart from the already quantified binary product
budget, all operations here are elementary. No extra bounded-search or
monotone-envelope recursion is required. -/
def evaluationStep (x : ℕ) : ℕ :=
  x+1 + x*x + x^(x^(x*x)) + binaryTaggedBudget x

theorem primrec_evaluationStep : Primrec evaluationStep := by
  have hm := Primrec.nat_mul.comp Primrec.id Primrec.id
  have hp := primrec_pow.comp Primrec.id (primrec_pow.comp Primrec.id hm)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.succ hm) hp)
    primrec_binary_tagged_budget

theorem evaluationStep_mono : Monotone evaluationStep := by
  intro s t hst
  have hm := Nat.mul_le_mul hst hst
  have hp : s^(s*s) ≤ t^(t*t) := by
    by_cases hz : t = 0
    · have hzs : s = 0 := by omega
      simp [hz,hzs]
    exact (Nat.pow_le_pow_left hst _).trans (Nat.pow_le_pow_right (by omega) hm)
  have hpp : s^(s^(s*s)) ≤ t^(t^(t*t)) := by
    by_cases hz : t = 0
    · have hzs : s = 0 := by omega
      simp [hz,hzs]
    exact (Nat.pow_le_pow_left hst _).trans (Nat.pow_le_pow_right (by omega) hp)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hst 1) hm) hpp)
    (binaryTaggedBudget_mono hst)

theorem evaluationStep_self (x : ℕ) : x ≤ evaluationStep x := by
  unfold evaluationStep
  omega

theorem evaluationStep_mul {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ x) :
    a*b ≤ evaluationStep x := by
  apply (Nat.mul_le_mul ha hb).trans
  unfold evaluationStep
  omega

theorem evaluationStep_inner {x r s m : ℕ} (hx : 1 ≤ x) (hr : r ≤ x) (hs : s ≤ x) (hm : m ≤ x) :
    innerBudget r s m ≤ evaluationStep x := by
  have hsm := Nat.mul_le_mul hs hm
  have he : r^(s*m) ≤ x^(x*x) :=
    (Nat.pow_le_pow_left hr _).trans (Nat.pow_le_pow_right hx hsm)
  have hp : s^(r^(s*m)) ≤ x^(x^(x*x)) :=
    (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right hx he)
  exact (Nat.add_le_add hsm hp).trans (by unfold evaluationStep; omega)

theorem evaluationStep_extension {x r s : ℕ} (hx : 1 ≤ x) (hr : r ≤ x) (hs : s ≤ x) :
    extensionBudget r s ≤ evaluationStep x := by
  have h := evaluationStep_inner hx hr hs hx
  simpa [innerBudget,extensionBudget] using h

theorem evaluationStep_binary {s x : ℕ} (hs : s ≤ x) : binaryTaggedBudget s ≤ evaluationStep x := by
  apply le_trans _ (evaluationStep_mono hs)
  unfold evaluationStep
  omega

theorem iterate_step_self (n x : ℕ) : x ≤ evaluationStep^[n] x :=
  Function.id_le_iterate_of_id_le (f:=evaluationStep) (fun x => evaluationStep_self x) n x

theorem iterate_step_mono (n : ℕ) : Monotone (evaluationStep^[n]) :=
  evaluationStep_mono.iterate n

theorem iterate_step_count_mono {n m x : ℕ} (h : n ≤ m) :
    evaluationStep^[n] x ≤ evaluationStep^[m] x :=
  Function.monotone_iterate_of_id_le (f:=evaluationStep) (fun x => evaluationStep_self x) h x

theorem LengthExpr.cost_le_rank (e : LengthExpr) : e.cost ≤ e.rank := by
  induction e <;> simp [LengthExpr.cost,LengthExpr.rank] <;> omega

theorem LengthExpr.parameter_le_rank (e : LengthExpr) : e.parameter ≤ e.rank := by
  induction e <;> simp [LengthExpr.parameter,LengthExpr.rank] <;> omega

theorem LengthExpr.eval_le_iterate (e : LengthExpr) (s x : ℕ)
    (hx : 1 ≤ x) (hs : s ≤ x) (hp : e.parameter ≤ x) :
    e.eval s ≤ evaluationStep^[e.cost] x := by
  induction e generalizing s x with
  | one => exact hx.trans (evaluationStep_self x)
  | binary => exact evaluationStep_binary hs
  | extend r e ih =>
    have hr : r ≤ x := (le_max_left _ _).trans hp
    have he : e.parameter ≤ x := (le_max_right _ _).trans hp
    have h := ih (extensionBudget r s) (evaluationStep x) (hx.trans (evaluationStep_self x))
      (evaluationStep_extension hx hr hs) (he.trans (evaluationStep_self x))
    simpa only [LengthExpr.eval,LengthExpr.cost,Function.iterate_succ_apply] using h
  | expand r e ih =>
    have hr : r ≤ x := (le_max_left _ _).trans hp
    have he : e.parameter ≤ x := (le_max_right _ _).trans hp
    have h := ih s x hx hs he
    have hmul := evaluationStep_mul h (hr.trans (iterate_step_self e.cost x))
    simpa only [LengthExpr.eval,LengthExpr.cost,Function.iterate_succ_apply'] using hmul
  | compose r a b ha hb =>
    have hr : r ≤ x := (le_max_left _ _).trans hp
    have hap : a.parameter ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have hbp : b.parameter ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    let y := evaluationStep^[a.cost] x
    have hxy : x ≤ y := iterate_step_self a.cost x
    have hA : a.eval s ≤ y := ha s x hx hs hap
    let z := evaluationStep^[b.cost] (evaluationStep y)
    have hyz : y ≤ z := (evaluationStep_self y).trans (iterate_step_self b.cost (evaluationStep y))
    have hB : b.eval (innerBudget r s (a.eval s)) ≤ z :=
      hb _ _ ((hx.trans hxy).trans (evaluationStep_self y))
        (evaluationStep_inner (hx.trans hxy) (hr.trans hxy) (hs.trans hxy) hA)
        (hbp.trans (hxy.trans (evaluationStep_self y)))
    have hh := evaluationStep_mul (hA.trans hyz) hB
    change a.eval s * b.eval (innerBudget r s (a.eval s)) ≤ _
    have eq : a.cost+b.cost+2 = (b.cost+1)+(a.cost+1) := by omega
    rw [LengthExpr.cost,eq,Function.iterate_add_apply,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact hh

def rankedBudget (c s : ℕ) : ℕ := evaluationStep^[c] (max 1 (max c s))

theorem primrec_rankedBudget : Primrec₂ rankedBudget := by
  exact Primrec.nat_iterate Primrec.fst
    (Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_max.comp Primrec.fst Primrec.snd))
    (primrec_evaluationStep.comp₂ Primrec₂.right)

theorem rankedBudget_mono {c d s t : ℕ} (hcd : c ≤ d) (hst : s ≤ t) :
    rankedBudget c s ≤ rankedBudget d t := by
  apply le_trans (iterate_step_count_mono hcd)
  exact iterate_step_mono d (max_le_max le_rfl (max_le_max hcd hst))

theorem RankedExpr.bounded {X A F : Type} {f : F → X → A} {R : Setoid X} {ε : ℚ}
    {c : ℕ} (h : RankedExpr f R ε c) :
    TaggedBound f R ε (rankedBudget c) := by
  obtain ⟨e,he,H⟩ := h
  apply H.mono
  intro s
  let x := max 1 (max c s)
  exact (e.eval_le_iterate s x (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    (e.parameter_le_rank.trans (he.trans ((le_max_left _ _).trans (le_max_right _ _))))).trans
    (iterate_step_count_mono (e.cost_le_rank.trans he))

theorem TaggedBound.den_le {X A F : Type} {f : F → X → A} {R : Setoid X} {ε : ℚ}
    {B : ℕ → ℕ} (h : TaggedBound f R ε B) : ε.den ≤ B 1 := by
  obtain ⟨n,hn,hN,H⟩ := h 1 1 1 le_rfl le_rfl (by decide)
  obtain ⟨w,hw,_⟩ := H (fun _ => 0)
  rw [← hw 0, density,Nat.card_fin]
  have hd := Rat.den_dvd (variableCount (w 0) : ℤ) (n : ℤ)
  have hd' : ((variableCount (w 0) : ℚ)/n).den ∣ n := by
    simpa only [Rat.divInt_eq_div,Int.cast_natCast,Int.natCast_dvd_natCast] using hd
  exact (Nat.le_of_dvd hn hd').trans hN

end Equipartitions
