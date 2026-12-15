module

public import Equipartitions.Quantitative.ArithmeticLayers
public import Mathlib.Combinatorics.HalesJewett

/-! # Quantitative ordinary Hales–Jewett

Shelah's alphabet reduction, in mathlib's combinatorial-line and
subspace language. The two-letter step uses threshold words; no
uniform positive density of ordinary variables is assumed.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions

open Combinatorics

/-- An elementary step large enough for a vector-colour pigeonhole step. -/
def classicalStep (x : ℕ) : ℕ := x + x^(x^x) + 1

theorem classicalStep_self (x : ℕ) : x ≤ classicalStep x := by
  unfold classicalStep; omega

theorem classicalStep_mono : Monotone classicalStep := by
  intro x y h
  by_cases hy : y = 0
  · have hx : x = 0 := by omega
    subst x; subst y; rfl
  have hp : x^x ≤ y^y :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) h)
  exact Nat.add_le_add_right (Nat.add_le_add h
    ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) hp))) _

private theorem threshold_line {A C : Type} [Fintype C] (a b : A)
    (χ : (Fin (Fintype.card C+1) → A) → C) :
    ∃ l : Line A (Fin (Fintype.card C+1)), χ (l a) = χ (l b) := by
  classical
  let m := Fintype.card C+1
  let w (i : Fin (m+1)) (j : Fin m) := if j.val < i.val then a else b
  have h : ¬ Function.Injective (fun i => χ (w i)) := by
    intro hi
    have hh := Fintype.card_le_of_injective _ hi
    simp [m] at hh
  obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp h
  suffices H : ∀ i j : Fin (m+1), i < j → χ (w i) = χ (w j) →
      ∃ l : Line A (Fin m), χ (l a) = χ (l b) by
    rcases lt_or_gt_of_ne hn with h | h
    · exact H i j h he
    · exact H j i h he.symm
  intro i j hij hc
  let idx (s : Fin m) : Option A :=
    if s.val < i.val then some a else if j.val ≤ s.val then some b else none
  let l : Line A (Fin m) := ⟨idx,⟨⟨i.val,by omega⟩,by simp [idx,show ¬ j.val ≤ i.val by omega]⟩⟩
  have ea : l a = w j := by
    funext s
    simp only [Line.coe_apply,l,idx,w]
    by_cases hs : s.val < i.val
    · have ht : s.val < j.val := by omega
      simp [hs,ht]
    · by_cases ht : s.val < j.val
      · simp [hs,ht,show ¬ j.val ≤ s.val by omega]
      · simp [hs,ht,show j.val ≤ s.val by omega]
  have eb : l b = w i := by
    funext s
    simp only [Line.coe_apply,l,idx,w]
    by_cases hs : s.val < i.val
    · simp [hs]
    · by_cases ht : j.val ≤ s.val <;> simp [hs,ht]
  exact ⟨l,ea ▸ eb ▸ hc.symm⟩

private def cat {A : Type} {n m : ℕ} (u : Fin n → A) (v : Fin m → A) : Fin (n+m) → A :=
  Fin.addCases (motive:=fun _ => A) u v

private theorem collapse_eq {A : Type} [DecidableEq A] (a b : A) (x y : A)
    (h : (if x = b then a else x) = (if y = b then a else y)) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hx : x = b <;> by_cases hy : y = b <;> simp_all

/-- A block subspace on which collapsing the pair of letters leaves all
colours unchanged. The bound is an elementary iteration; P bounds the
palette after taking all vectors on the parameter tuple. -/
private theorem collapse_subspace (A : Type) [Fintype A] [Nonempty A] [DecidableEq A]
    (a b : A) (t P x : ℕ) (hA : Fintype.card A ≤ x) (hP : P ≤ x) (hx : 1 ≤ x) :
    ∀ (C : Type) [Fintype C] [Nonempty C],
    Fintype.card C ^ (Fintype.card A ^ t) ≤ P →
    ∃ n : ℕ, n ≤ classicalStep^[t] x ∧
      ∀ χ : (Fin n → A) → C,
      ∃ S : Subspace (Fin t) A (Fin n),
        ∀ u v : Fin t → A,
          (∀ i, (if u i = b then a else u i) = (if v i = b then a else v i)) →
          χ (S u) = χ (S v) := by
  classical
  induction t with
  | zero =>
    intro C _ _ _
    refine ⟨0,by simp,fun χ => ⟨⟨Fin.elim0,fun j => Fin.elim0 j⟩,fun u v _ => ?_⟩⟩
    congr 1
    funext i; exact Fin.elim0 i
  | succ t ih =>
    intro C _ _ hc
    have ha : 1 ≤ Fintype.card A := Fintype.card_pos
    have hC : 1 ≤ Fintype.card C := Fintype.card_pos
    have hcP : Fintype.card C ≤ P := (Nat.le_pow (Nat.pow_pos ha)).trans hc
    have hp' : Fintype.card (A → C) ^ (Fintype.card A ^ t) ≤ P := by
      rw [Fintype.card_fun,← Nat.pow_mul,mul_comm,← pow_succ]
      exact hc
    obtain ⟨n,hn,H⟩ := ih (A → C) hp'
    let D := (Fin n → A) → C
    let m := Fintype.card D+1
    let X := classicalStep^[t] x
    have hxx : x ≤ X := Function.id_le_iterate_of_id_le classicalStep_self t x
    have hD : Fintype.card D ≤ X^(X^X) := by
      rw [show Fintype.card D = Fintype.card C^(Fintype.card A^n) by simp [D]]
      exact (Nat.pow_le_pow_left (hcP.trans (hP.trans hxx)) _).trans
        (Nat.pow_le_pow_right (hx.trans hxx)
          ((Nat.pow_le_pow_left (hA.trans hxx) _).trans (Nat.pow_le_pow_right (hx.trans hxx) hn)))
    refine ⟨n+m,?_,fun χ => ?_⟩
    · rw [Function.iterate_succ_apply']
      unfold classicalStep
      change n+(Fintype.card D+1) ≤ X+X^(X^X)+1
      omega
    obtain ⟨l,hl⟩ := threshold_line a b (fun w : Fin m → A => fun u : Fin n → A => χ (cat u w))
    obtain ⟨S,hS⟩ := H (fun u c => χ (cat u (l c)))
    let T : Subspace (Fin (t+1)) A (Fin (n+m)) :=
      ⟨cat (Sum.map id Fin.castSucc ∘ S.idxFun)
        (fun i => (l.idxFun i).elim (.inr (Fin.last t)) Sum.inl),
        fun e => by
          induction e using Fin.lastCases with
          | last =>
            obtain ⟨i,hi⟩ := l.proper
            exact ⟨Fin.natAdd n i,by simp [cat,hi]⟩
          | cast e =>
            obtain ⟨i,hi⟩ := S.proper e
            exact ⟨Fin.castAdd m i,by simp [cat,hi]⟩⟩
    have hT (u : Fin (t+1) → A) :
        T u = cat (S (u ∘ Fin.castSucc)) (l (u (Fin.last t))) := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        have hr : cat (S (u ∘ Fin.castSucc)) (l (u (Fin.last t))) (Fin.castAdd m i) =
            S (u ∘ Fin.castSucc) i := @Fin.addCases_left n m (fun _ => A) _ _ i
        rw [hr]
        simp only [T,Subspace.coe_apply,cat,Fin.addCases_left,Function.comp_apply]
        cases S.idxFun i <;> rfl
      | right i =>
        simp only [T,Subspace.coe_apply,cat,Fin.addCases_right,Line.coe_apply]
        cases l.idxFun i <;> rfl
    refine ⟨T,fun u v huv => ?_⟩
    rw [hT,hT]
    refine (congrFun (hS (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) (fun i => huv i.castSucc))
      (u (Fin.last t))).trans ?_
    rcases collapse_eq a b _ _ (huv (Fin.last t)) with h | ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [h]
    · rw [h,h']; exact congrFun hl _
    · rw [h,h']; exact (congrFun hl _).symm

/-- A fixed elementary iteration removes one letter. Recursing on the
alphabet size therefore requires two arithmetic recursion layers. -/
def classicalHJBudget : ℕ → ℕ → ℕ
  | 0, _ => 1
  | a+1, c =>
    let t := classicalHJBudget a c
    let p := c^((a+1)^t)
    classicalStep^[t] (max 1 (max (a+1) (max p t)))

theorem classicalHJBudget_pos (a c : ℕ) : 0 < classicalHJBudget a c := by
  cases a with
  | zero => simp [classicalHJBudget]
  | succ a =>
    unfold classicalHJBudget
    exact (show 0 < max 1 (max (a+1) (max (c^((a+1)^classicalHJBudget a c)) (classicalHJBudget a c))) by omega).trans_le
      (Function.id_le_iterate_of_id_le classicalStep_self _ _)

/-- The actual ordinary Hales–Jewett witness at bounded length. -/
theorem classicalHJ_bounded (a : ℕ) :
    ∀ (A C : Type) [Fintype A] [Fintype C] [Nonempty C],
      Fintype.card A = a → ∃ n : ℕ, 0 < n ∧ n ≤ classicalHJBudget a (Fintype.card C) ∧
        ∀ χ : (Fin n → A) → C, ∃ l : Line A (Fin n), l.IsMono χ := by
  classical
  induction a with
  | zero =>
    intro A C _ _ _ h
    refine ⟨1,by omega,le_rfl,fun _ => ⟨Line.diagonal A (Fin 1),Classical.arbitrary C,?_⟩⟩
    intro x; exact ((Fintype.card_eq_zero_iff.mp h).false x).elim
  | succ a ih =>
    intro A C _ _ _ h
    let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    let b := Classical.arbitrary A
    by_cases hz : a = 0
    · let : Subsingleton A := ⟨Fintype.card_le_one_iff.mp (show Fintype.card A ≤ 1 by omega)⟩
      refine ⟨1,by omega,classicalHJBudget_pos _ _,fun χ =>
        ⟨Line.diagonal A (Fin 1),χ (fun _ => b),fun y => ?_⟩⟩
      congr 1
      funext i; exact Subsingleton.elim _ _
    let B := {x : A // x ≠ b}
    let : Fintype B := inferInstance
    have hb : Fintype.card B = a := by
      have hh := Fintype.card_subtype_compl (p := fun x : A => x = b)
      have h' : Fintype.card {x : A // x = b} = 1 := Fintype.card_unique
      rw [h',h] at hh
      simpa [B] using hh
    let : Nonempty B := Fintype.card_pos_iff.mp (by omega)
    let z := Classical.arbitrary B
    obtain ⟨t,ht,htB,H⟩ := ih B C hb
    let s := classicalHJBudget a (Fintype.card C)
    let P := Fintype.card C ^ ((a+1)^s)
    let X := max 1 (max (a+1) (max P s))
    have hP : Fintype.card C ^ (Fintype.card A ^ t) ≤ P := by
      rw [h]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.pow_le_pow_right (by omega) htB)
    obtain ⟨n,hn,F⟩ := collapse_subspace A z.val b t P X
      (by rw [h]; exact (le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (le_max_left _ _) C hP
    have hp : 0 < n := by
      obtain ⟨S,_⟩ := F (fun _ => Classical.arbitrary C)
      obtain ⟨i,_⟩ := S.proper ⟨0,ht⟩
      exact Nat.zero_lt_of_lt i.isLt
    refine ⟨n,hp,hn.trans (Function.monotone_iterate_of_id_le classicalStep_self htB X),
      fun χ => ?_⟩
    obtain ⟨S,hS⟩ := F χ
    obtain ⟨l,c,hl⟩ := H (fun u => χ (S (Subtype.val ∘ u)))
    let L : Line A (Fin n) :=
      ⟨fun i => (S.idxFun i).elim some (fun j => (l.idxFun j).map Subtype.val),
       by
         obtain ⟨j,hj⟩ := l.proper
         obtain ⟨i,hi⟩ := S.proper j
         exact ⟨i,by simp [hi,hj]⟩⟩
    have hL (y : A) :
        L y = S (fun j => ((l.idxFun j).map Subtype.val).getD y) := by
      funext i
      simp only [L,Line.coe_apply,Subspace.coe_apply]
      cases S.idxFun i <;> rfl
    refine ⟨L,c,fun y => ?_⟩
    rw [hL]
    let w : B := if hy : y ≠ b then ⟨y,hy⟩ else z
    have eq (j : Fin t) :
        (if ((l.idxFun j).map Subtype.val).getD y = b then z.val else
          ((l.idxFun j).map Subtype.val).getD y) =
        (if (l w j).val = b then z.val else (l w j).val) := by
      rw [ite_eq_right (l w j).property]
      cases hj : l.idxFun j with
      | some v => simp [hj,v.property]
      | none =>
        by_cases hy : y = b
        · simp [hj,hy,w]
        · simp [hj,hy,w]
    exact (hS _ _ eq).trans (hl w)

/-- Monotonicity in the number of colours. -/
theorem classicalHJBudget_palette_mono (a : ℕ) {c d : ℕ} (h : c ≤ d) :
    classicalHJBudget a c ≤ classicalHJBudget a d := by
  induction a with
  | zero => rfl
  | succ a ih =>
    unfold classicalHJBudget
    by_cases hd : d = 0
    · have hc : c = 0 := by omega
      rw [hd,hc]
    have hp : c^((a+1)^classicalHJBudget a c) ≤ d^((a+1)^classicalHJBudget a d) :=
      (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by omega) ih))
    exact (classicalStep_mono.iterate _ (max_le_max le_rfl (max_le_max le_rfl (max_le_max hp ih)))).trans
      (Function.monotone_iterate_of_id_le classicalStep_self ih _)

theorem classicalHJBudget_alphabet_mono (c : ℕ) : Monotone (fun a => classicalHJBudget a c) := by
  apply monotone_nat_of_le_succ
  intro a
  let t := classicalHJBudget a c
  let X := max 1 (max (a+1) (max (c^((a+1)^t)) t))
  change t ≤ classicalStep^[t] X
  have ht : t ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ht.trans (Function.id_le_iterate_of_id_le classicalStep_self t X)

theorem classicalHJBudget_mono {a b c d : ℕ} (ha : a ≤ b) (hc : c ≤ d) :
    classicalHJBudget a c ≤ classicalHJBudget b d :=
  (classicalHJBudget_palette_mono a hc).trans (classicalHJBudget_alphabet_mono d ha)

theorem primrec_classicalStep : Primrec classicalStep :=
  Primrec.succ.comp (Primrec.nat_add.comp Primrec.id
    (primrec_pow.comp Primrec.id (primrec_pow.comp Primrec.id Primrec.id)))

theorem layer_classicalStep : ArithmeticLayer 0 classicalStep :=
  (ArithmeticLayer.ident.add (ArithmeticLayer.ident.pow
    (ArithmeticLayer.ident.pow ArithmeticLayer.ident))).succ

/-- Step of alphabet recursion, on (palette, alphabet size minus one,
previous bound). -/
def classicalHJStep (p : ℕ × ℕ × ℕ) : ℕ :=
  classicalStep^[p.2.2] (max 1 (max (p.2.1+1) (max (p.1^((p.2.1+1)^p.2.2)) p.2.2)))

theorem primrec_classicalHJStep : Primrec classicalHJStep := by
  unfold classicalHJStep
  have ht : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have ha : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1+1) := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_iterate ht (Primrec.nat_max.comp (Primrec.const 1)
    (Primrec.nat_max.comp ha (Primrec.nat_max.comp
      (primrec_pow.comp Primrec.fst (primrec_pow.comp ha ht)) ht)))
    (primrec_classicalStep.comp₂ Primrec₂.right)

open ArithmeticLayer in
theorem layer_classicalHJStep : ArithmeticLayer 1 classicalHJStep := by
  unfold classicalHJStep
  exact .iterate (snd.comp snd) ((natConst 1).max ((fst.comp snd).succ.max
    ((fst.pow ((fst.comp snd).succ.pow (snd.comp snd))).max (snd.comp snd))))
    (layer_classicalStep.comp .snd)

theorem primrec_classicalHJBudget : Primrec₂ classicalHJBudget := by
  have H := Primrec.nat_rec (Primrec.const 1 : Primrec (fun _ : ℕ => (1:ℕ)))
    (g := fun c p => classicalHJStep (c,p)) primrec_classicalHJStep
  have eq (a c : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 1 (fun n t => classicalHJStep (c,n,t)) a =
      classicalHJBudget a c := by
    induction a with
    | zero => rfl
    | succ a ih => change classicalHJStep (c,a,_) = classicalHJStep (c,a,_); rw [ih]
  exact ((H.comp Primrec.snd Primrec.fst).of_eq (fun p => eq p.1 p.2))

theorem layer_classicalHJBudget :
    ArithmeticLayer 2 (fun p : ℕ × ℕ => classicalHJBudget p.1 p.2) := by
  have H : ArithmeticLayer 2 (fun p : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 1
      (fun a t => classicalHJStep (p.1,a,t)) p.2) :=
    .paramRec (n:=1) (f:=fun c a t => classicalHJStep (c,a,t)) (.natConst 1) layer_classicalHJStep
  have eq : (fun p : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 1
      (fun a t => classicalHJStep (p.2,a,t)) p.1) =
      (fun p : ℕ × ℕ => classicalHJBudget p.1 p.2) := by
    funext p
    obtain ⟨a,c⟩ := p
    induction a with
    | zero => rfl
    | succ a ih => change classicalHJStep (c,a,_) = classicalHJStep (c,a,_); rw [ih]
  exact eq ▸ H.comp (.pair .snd .fst)

end Equipartitions
