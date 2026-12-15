module

public import Equipartitions.Quantitative.ClassicalHJ

/-! # First-occurrence fusion

The specialization to rigid surjections of Shelah's Graham–Rothschild
argument (1988, Theorem 2.2). All choices for an already occurring
letter become invisible to the colouring. The final finite Ramsey
selection is separate from the fusion.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions
namespace Dual

open Combinatorics

/-- Two words have the same set of letters in every initial segment. -/
def SameFirsts {t k : ℕ} (f g : Fin t → Fin k) : Prop :=
  ∀ i : ℕ, ∀ a : Fin k,
    (∃ j : Fin t, j.val < i ∧ f j = a) ↔ (∃ j : Fin t, j.val < i ∧ g j = a)

theorem SameFirsts.prefix {t k : ℕ} {f g : Fin (t+1) → Fin k} (h : SameFirsts f g) :
    SameFirsts (f ∘ Fin.castSucc) (g ∘ Fin.castSucc) := by
  intro i a
  have eq (w : Fin (t+1) → Fin k) :
      (∃ j : Fin t, j.val < i ∧ (w ∘ Fin.castSucc) j = a) ↔
      (∃ j : Fin (t+1), j.val < min i t ∧ w j = a) := by
    constructor
    · rintro ⟨j,hj,hja⟩
      exact ⟨j.castSucc,by simpa using lt_min hj j.isLt,hja⟩
    · rintro ⟨j,hj,hja⟩
      have ht : j.val < t := (lt_min_iff.mp hj).2
      exact ⟨⟨j.val,ht⟩,(lt_min_iff.mp hj).1,hja⟩
  rw [eq,eq]
  exact h _ _

theorem SameFirsts.range {t k : ℕ} {f g : Fin t → Fin k} (h : SameFirsts f g) (a : Fin k) :
    (∃ i, f i = a) ↔ (∃ i, g i = a) := by
  simpa [Fin.isLt] using h t a

theorem SameFirsts.last {t k : ℕ} {f g : Fin (t+1) → Fin k} (h : SameFirsts f g)
    (hne : f (Fin.last t) ≠ g (Fin.last t)) :
    (∃ i : Fin t, f i.castSucc = f (Fin.last t)) ∧
    (∃ i : Fin t, f i.castSucc = g (Fin.last t)) ∧
    (∃ i : Fin t, g i.castSucc = f (Fin.last t)) ∧
    (∃ i : Fin t, g i.castSucc = g (Fin.last t)) := by
  obtain ⟨i,hi⟩ := (h.range _).mp ⟨Fin.last t,rfl⟩
  obtain ⟨j,hj⟩ := (h.range _).mpr ⟨Fin.last t,rfl⟩
  have hi' : i ≠ Fin.last t := by intro he; rw [he] at hi; exact hne hi.symm
  have hj' : j ≠ Fin.last t := by intro he; rw [he] at hj; exact hne hj
  have h₁ : ∃ i : Fin t, g i.castSucc = f (Fin.last t) :=
    ⟨i.castPred hi',by simpa using hi⟩
  have h₂ : ∃ j : Fin t, f j.castSucc = g (Fin.last t) :=
    ⟨j.castPred hj',by simpa using hj⟩
  exact ⟨(h.prefix.range _).mpr h₁,h₂,h₁,(h.prefix.range _).mp h₂⟩

/-- One step, using the ordinary Hales–Jewett theorem over the earlier
positions. Unlike the qualitative dual-Ramsey step, only the letters
that actually occur in the prefix may be substituted for the last one. -/
theorem insensitive_last_bounded (d k : ℕ) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n, d ≤ n ∧ n ≤ d+classicalHJBudget d (Fintype.card C^(k^d)) ∧
      ∀ χ : (Fin n → Fin k) → C, ∃ E : Fin n → Fin (d+1),
        Rigid E ∧ ∀ f : Fin d → Fin k, ∀ a b,
          (∃ x, f x = a) → (∃ x, f x = b) →
          χ (push f a ∘ E) = χ (push f b ∘ E) := by
  classical
  obtain ⟨N,hn,hN,H⟩ := classicalHJ_bounded d (Fin d) ((Fin d → Fin k) → C) (by simp)
  have hc : Fintype.card ((Fin d → Fin k) → C) = Fintype.card C^(k^d) := by simp
  rw [hc] at hN
  refine ⟨d+N,Nat.le_add_right _ _,Nat.add_le_add_left hN _,fun χ => ?_⟩
  let color (u : Fin N → Fin d) (f : Fin d → Fin k) := χ (cat f (f ∘ u))
  obtain ⟨l,c,hc⟩ := H color
  let v (i : Fin N) := ((l.idxFun i).map Fin.castSucc).getD (Fin.last d)
  let E := cat (Fin.castSucc ∘ id) v
  refine ⟨E,append_rigid (u:=id) ⟨Function.surjective_id,?_⟩ v ?_,?_⟩
  · intro i j h x hx; exact ⟨i,by change x = j at hx; subst x; exact h,rfl⟩
  · obtain ⟨i,hi⟩ := l.proper; exact ⟨i,by simp [v,hi]⟩
  intro f a b ha hb
  have key (z : Fin k) (hz : ∃ x, f x = z) : χ (push f z ∘ E) = c f := by
    obtain ⟨x,rfl⟩ := hz
    have eq : push f (f x) ∘ E = cat f (f ∘ l x) := by
      funext i
      induction i using Fin.addCases with
      | left i => simp [E,cat]
      | right i =>
        simp only [Function.comp_apply,E,cat,Fin.addCases_right,v,Combinatorics.Line.apply_def]
        cases h : l.idxFun i <;> simp
    rw [eq]
    exact congrFun (hc x) f
  exact (key a ha).trans (key b hb).symm

/-- A single common numerical majorant for the fusion step. -/
def firstsStep (x : ℕ) : ℕ := x+classicalHJBudget x (x^(x^x))+1

theorem firstsStep_self (x : ℕ) : x ≤ firstsStep x := by unfold firstsStep; omega

theorem firstsStep_mono : Monotone firstsStep := by
  intro x y h
  by_cases hy : y = 0
  · have hx : x = 0 := by omega
    rw [hx,hy]
  have hp : x^x ≤ y^y :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) h)
  exact Nat.add_le_add_right (Nat.add_le_add h (classicalHJBudget_mono h
    ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) hp)))) _

/-- Stabilization in exactly t dimensions. The number of colours in
all parameter-vector colourings is absorbed into the bound P. -/
theorem firsts_bounded (k t P x : ℕ) (hk : k ≤ x) (hP : P ≤ x) (hx : 1 ≤ x) (hkp : 0 < k) :
    ∀ (C : Type) [Fintype C] [Nonempty C], Fintype.card C^(k^t) ≤ P →
      ∃ n, t ≤ n ∧ n ≤ firstsStep^[t] x ∧
        ∀ χ : (Fin n → Fin k) → C, ∃ E : Fin n → Fin t, Rigid E ∧
          ∀ f g : Fin t → Fin k, SameFirsts f g → χ (f ∘ E) = χ (g ∘ E) := by
  classical
  induction t with
  | zero =>
    intro C _ _ _
    refine ⟨0,le_rfl,by simp,fun χ => ⟨id,⟨Function.surjective_id,?_⟩,?_⟩⟩
    · intro i; exact Fin.elim0 i
    · intro f g _
      congr 1
      funext i; exact Fin.elim0 i
  | succ t ih =>
    intro C _ _ hc
    have hcP : Fintype.card C ≤ P := (Nat.le_pow (Nat.pow_pos hkp)).trans hc
    have hp' : Fintype.card (Fin k → C)^(k^t) ≤ P := by
      rw [Fintype.card_fun,Fintype.card_fin,← Nat.pow_mul,mul_comm,← pow_succ]
      exact hc
    let : Nonempty (Fin k) := ⟨⟨0,hkp⟩⟩
    obtain ⟨d,hd,hdB,D⟩ := ih (Fin k → C) hp'
    obtain ⟨n,_,hn,L⟩ := insensitive_last_bounded d k C
    let X := firstsStep^[t] x
    have hxx : x ≤ X := Function.id_le_iterate_of_id_le firstsStep_self t x
    have hp : Fintype.card C^(k^d) ≤ X^(X^X) :=
      (Nat.pow_le_pow_left (hcP.trans (hP.trans hxx)) _).trans
        (Nat.pow_le_pow_right (hx.trans hxx)
          ((Nat.pow_le_pow_left (hk.trans hxx) _).trans (Nat.pow_le_pow_right (hx.trans hxx) hdB)))
    have hn' : n ≤ firstsStep^[t+1] x := by
      rw [Function.iterate_succ_apply']
      apply hn.trans
      exact (Nat.add_le_add hdB (classicalHJBudget_mono hdB hp)).trans (by change X+classicalHJBudget X (X^(X^X)) ≤ X+classicalHJBudget X (X^(X^X))+1; omega)
    have hdim : t+1 ≤ n := by
      obtain ⟨E,hE,_⟩ := L (fun _ => Classical.arbitrary C)
      have hh := Fintype.card_le_of_surjective E hE.1
      simp only [Fintype.card_fin] at hh
      omega
    refine ⟨n,hdim,hn',fun χ => ?_⟩
    obtain ⟨p,hp,ins⟩ := L χ
    obtain ⟨w,hw,old⟩ := D (fun u z => χ (push u z ∘ p))
    let E := extend w ∘ p
    have he (f : Fin (t+1) → Fin k) : f ∘ E =
        push ((f ∘ Fin.castSucc) ∘ w) (f (Fin.last t)) ∘ p := by
      funext i
      simp only [E,Function.comp_apply]
      induction p i using Fin.lastCases <;> simp [extend,push]
    refine ⟨E,(extend_rigid hw).comp hp,fun f g h => ?_⟩
    rw [he,he]
    have eq := congrFun (old (f ∘ Fin.castSucc) (g ∘ Fin.castSucc) h.prefix) (f (Fin.last t))
    refine eq.trans ?_
    by_cases hfg : f (Fin.last t) = g (Fin.last t)
    · rw [hfg]
    obtain ⟨_,_,ha,hb⟩ := h.last hfg
    apply ins
    · obtain ⟨a,ha⟩ := ha
      obtain ⟨i,hi⟩ := hw.1 a
      exact ⟨i,by simp [hi,ha]⟩
    · obtain ⟨b,hb⟩ := hb
      obtain ⟨i,hi⟩ := hw.1 b
      exact ⟨i,by simp [hi,hb]⟩

def firstsBudget (k t c : ℕ) : ℕ := firstsStep^[t] (max 1 (max k (c^(k^t))))

theorem firsts_canonical (k t : ℕ) (hk : 0 < k) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n, t ≤ n ∧ n ≤ firstsBudget k t (Fintype.card C) ∧
      ∀ χ : (Fin n → Fin k) → C, ∃ E : Fin n → Fin t, Rigid E ∧
        ∀ f g : Fin t → Fin k, SameFirsts f g → χ (f ∘ E) = χ (g ∘ E) :=
  firsts_bounded k t _ _ ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _) hk C le_rfl

theorem primrec_firstsStep : Primrec firstsStep :=
  Primrec.succ.comp (Primrec.nat_add.comp Primrec.id
    (primrec_classicalHJBudget.comp Primrec.id
      (primrec_pow.comp Primrec.id (primrec_pow.comp Primrec.id Primrec.id))))

open ArithmeticLayer in
theorem layer_firstsStep : ArithmeticLayer 2 firstsStep := by
  exact (ident.add (layer_classicalHJBudget.comp₂ ident (ident.pow (ident.pow ident)))).succ

theorem primrec_firstsBudget : Primrec (fun p : ℕ × ℕ × ℕ => firstsBudget p.1 p.2.1 p.2.2) := by
  unfold firstsBudget
  exact Primrec.nat_iterate (Primrec.fst.comp Primrec.snd) (Primrec.nat_max.comp (Primrec.const 1)
    (Primrec.nat_max.comp Primrec.fst (primrec_pow.comp (Primrec.snd.comp Primrec.snd)
      (primrec_pow.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))))
    (primrec_firstsStep.comp₂ Primrec₂.right)

open ArithmeticLayer in
theorem layer_firstsBudget :
    ArithmeticLayer 3 (fun p : ℕ × ℕ × ℕ => firstsBudget p.1 p.2.1 p.2.2) :=
  .iterate (fst.comp snd) ((natConst 1).max (fst.max
    ((snd.comp snd).pow (fst.pow (fst.comp snd))))) (layer_firstsStep.comp .snd)

end Dual
end Equipartitions
