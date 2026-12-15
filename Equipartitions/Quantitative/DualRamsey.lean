module

public import Equipartitions.Quantitative.DualFusion
public import Equipartitions.Quantitative.FiniteRamsey

/-! # Uniform quantitative finite dual Ramsey -/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions
namespace Dual

/-- Least position of a letter in a surjection. -/
noncomputable def firstIndex {n k : ℕ} (f : Fin n → Fin k) (hf : Rigid f) (a : Fin k) : Fin n :=
  Fin.find (fun i => f i = a) (hf.1 a)

theorem firstIndex_spec {n k : ℕ} {f : Fin n → Fin k} (hf : Rigid f) (a : Fin k) :
    f (firstIndex f hf a) = a := Fin.find_spec (hf.1 a)

theorem firstIndex_le {n k : ℕ} {f : Fin n → Fin k} (hf : Rigid f) {i : Fin n} {a : Fin k}
    (hi : f i = a) : firstIndex f hf a ≤ i := by
  apply le_of_not_gt
  exact fun h => Fin.find_min (hf.1 a) h hi

theorem firstIndex_mono {n k : ℕ} {f : Fin n → Fin k} (hf : Rigid f) :
    StrictMono (firstIndex f hf) := by
  intro a b hab
  obtain ⟨i,hi,he⟩ := hf.2 a b hab _ (firstIndex_spec hf b)
  exact (firstIndex_le hf he).trans_lt hi

theorem firstIndex_zero {n k : ℕ} [NeZero n] {f : Fin n → Fin (k+1)} (hf : Rigid f) :
    firstIndex f hf 0 = 0 := by
  have he : f 0 = 0 := by
    by_contra h
    obtain ⟨i,hi,_⟩ := hf.2 0 (f 0) (Fin.pos_iff_ne_zero.mpr h) 0 rfl
    exact (not_lt_of_ge (Fin.zero_le _)) hi
  exact le_antisymm (firstIndex_le hf he) (Fin.zero_le _)

/-- The set of first positions of the labels other than zero. -/
noncomputable def signature {n k : ℕ} (f : Fin n → Fin (k+1)) (hf : Rigid f) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => (firstIndex f hf i.succ).val)

theorem signature_card {n k : ℕ} {f : Fin n → Fin (k+1)} (hf : Rigid f) :
    (signature f hf).card = k := by
  unfold signature
  rw [Finset.card_image_of_injective]
  · simp
  exact (Fin.val_injective.comp ((firstIndex_mono hf).injective.comp (Fin.succ_injective k)))

theorem signature_mem {n k : ℕ} {f : Fin n → Fin (k+1)} (hf : Rigid f) (i : Fin k) :
    (firstIndex f hf i.succ).val ∈ signature f hf :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- Ordered first occurrences are determined by their unordered set;
the first occurrence of zero always occupies position zero. -/
theorem signature_sameFirsts {n k : ℕ} [NeZero n] {f g : Fin n → Fin (k+1)}
    (hf : Rigid f) (hg : Rigid g) (h : signature f hf = signature g hg) :
    SameFirsts f g := by
  have eq (a : Fin (k+1)) : firstIndex f hf a = firstIndex g hg a := by
    induction a using Fin.cases with
    | zero => rw [firstIndex_zero hf,firstIndex_zero hg]
    | succ i =>
      have he := Finset.orderEmbOfFin_unique (signature_card hf) (signature_mem hf)
        (f:=fun i : Fin k => (firstIndex f hf i.succ).val)
        (fun _ _ h => firstIndex_mono hf (Fin.succ_lt_succ_iff.mpr h))
      have he' := Finset.orderEmbOfFin_unique (signature_card hf)
        (f:=fun i : Fin k => (firstIndex g hg i.succ).val)
        (fun i => h.symm ▸ signature_mem hg i)
        (fun _ _ h => firstIndex_mono hg (Fin.succ_lt_succ_iff.mpr h))
      exact Fin.ext (congrFun (he.trans he'.symm) i)
  intro i a
  constructor
  · rintro ⟨j,hj,hja⟩
    exact ⟨_,(show (firstIndex g hg a).val ≤ j.val from (eq a) ▸ firstIndex_le hf hja).trans_lt hj,
      firstIndex_spec hg _⟩
  · rintro ⟨j,hj,hja⟩
    exact ⟨_,(show (firstIndex f hf a).val ≤ j.val from (eq a).symm ▸ firstIndex_le hg hja).trans_lt hj,
      firstIndex_spec hf _⟩

/-- Select D distinguished coordinates, using an ordinary Ramsey theorem
on the nonzero first occurrences. Unselected coordinates are mapped to
zero. -/
theorem select_firsts (k D M : ℕ) (_hkd : k ≤ D) (C : Type) [Fintype C] [Nonempty C]
    (hM : ramseyBudget k D (Fintype.card C) ≤ M)
    (χ : (Fin (M+1) → Fin (k+1)) → C)
    (hχ : ∀ f g, SameFirsts f g → χ f = χ g) :
    ∃ q : Fin (M+1) → Fin (D+1), Rigid q ∧
      ∀ f g : Fin (D+1) → Fin (k+1), Rigid f → Rigid g → χ (f ∘ q) = χ (g ∘ q) := by
  classical
  let T := Finset.Icc 1 M
  have ht : T.card = M := by simp [T,Nat.card_Icc]
  let col (S : Finset ℕ) : C := if h : ∃ f : Fin (M+1) → Fin (k+1),
      ∃ hf : Rigid f, signature f hf = S then χ h.choose else Classical.arbitrary C
  have key (f : Fin (M+1) → Fin (k+1)) (hf : Rigid f) :
      χ f = col (signature f hf) := by
    have e : ∃ g : Fin (M+1) → Fin (k+1), ∃ hg : Rigid g, signature g hg = signature f hf :=
      ⟨f,hf,rfl⟩
    unfold col
    rw [dite_eq_left e]
    obtain ⟨hg,he⟩ := e.choose_spec
    exact hχ _ _ (signature_sameFirsts hf hg he.symm)
  obtain ⟨U,hU,hu,hcol⟩ := finiteRamsey_bounded k D C T (ht ▸ hM) col
  let p (i : Fin D) : Fin (M+1) :=
    ⟨U.orderEmbOfFin hu i,(Finset.mem_Icc.mp (hU (U.orderEmbOfFin_mem hu i))).2.trans_lt (Nat.lt_succ_self _)⟩
  have hp (i : Fin D) : 0 < (p i).val :=
    (Finset.mem_Icc.mp (hU (U.orderEmbOfFin_mem hu i))).1
  have hpU (i : Fin D) : (p i).val ∈ U := U.orderEmbOfFin_mem hu i
  have ord : StrictMono p := fun _ _ h => (U.orderEmbOfFin hu).strictMono h
  let q (j : Fin (M+1)) : Fin (D+1) := if h : ∃ i, p i = j then h.choose.succ else 0
  have hq0 : q 0 = 0 := by
    have h : ¬ ∃ i, p i = 0 := by
      rintro ⟨i,hi⟩
      have hh := hp i
      rw [hi] at hh
      change 0 < (0:ℕ) at hh
      omega
    simp [q,h]
  have hq (i : Fin D) : q (p i) = i.succ := by
    have hh : ∃ j, p j = p i := ⟨i,rfl⟩
    unfold q
    rw [dite_eq_left hh,ord.injective hh.choose_spec]
  have back (j : Fin (M+1)) (h : q j ≠ 0) : ∃ i, p i = j ∧ q j = i.succ := by
    by_cases hpre : ∃ i, p i = j
    · exact ⟨hpre.choose,hpre.choose_spec,by simp [q,hpre]⟩
    · exact (h (by simp [q,hpre])).elim
  have rq : Rigid q := by
    constructor
    · intro a
      induction a using Fin.cases with
      | zero => exact ⟨0,hq0⟩
      | succ i => exact ⟨p i,hq i⟩
    · intro a b hab x hx
      obtain ⟨j,hj,he⟩ := back x (by rw [hx]; exact Fin.pos_iff_ne_zero.mp ((Fin.zero_le _).trans_lt hab))
      induction a using Fin.cases with
      | zero => exact ⟨0,by rw [← hj]; exact hp _,hq0⟩
      | succ i =>
        have hj' : b = j.succ := hx.symm.trans he
        exact ⟨p i,(ord (Fin.succ_lt_succ_iff.mp (hj' ▸ hab))).trans_eq hj,hq i⟩
  have sub (f : Fin (D+1) → Fin (k+1)) (hf : Rigid f) :
      signature (f ∘ q) (hf.comp rq) ⊆ U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    let j := firstIndex (f ∘ q) (hf.comp rq) i.succ
    have he : f (q j) = i.succ := firstIndex_spec (hf.comp rq) i.succ
    have hne : q j ≠ 0 := by
      intro hj
      rw [hj] at he
      obtain ⟨b,hb,_⟩ := hf.2 0 i.succ (Fin.succ_pos _) 0 he
      exact (not_lt_of_ge (Fin.zero_le _)) hb
    obtain ⟨l,hl,_⟩ := back j hne
    change j.val ∈ U
    rw [← hl]; exact hpU l
  exact ⟨q,rq,fun f g hf hg =>
    (key _ (hf.comp rq)).trans ((hcol _ (sub f hf) _ (sub g hg)
      (signature_card _) (signature_card _)).trans (key _ (hg.comp rq)).symm)⟩

/-- The uniform numerical bound for the ordinary dual Ramsey theorem. -/
def dualBudget (k D c : ℕ) : ℕ :=
  firstsBudget k (ramseyBudget (k-1) (D-1) c+1) c

theorem dualRamsey_bounded (k D : ℕ) (hk : 0 < k) (hkd : k ≤ D)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ n, D ≤ n ∧ n ≤ dualBudget k D (Fintype.card C) ∧
      ∀ χ : (Fin n → Fin k) → C, ∃ E : Fin n → Fin D, Rigid E ∧
        ∀ f g : Fin D → Fin k, Rigid f → Rigid g → χ (f ∘ E) = χ (g ∘ E) := by
  classical
  cases k with
  | zero => omega
  | succ k =>
    cases D with
    | zero => omega
    | succ D =>
      let M := ramseyBudget k D (Fintype.card C)
      obtain ⟨n,hn,hN,H⟩ := firsts_canonical (k+1) (M+1) hk C
      have hDM : D ≤ M := ramseyBudget_ge k D _ Fintype.card_pos
      refine ⟨n,by omega,hN,fun χ => ?_⟩
      obtain ⟨E,hE,hcol⟩ := H χ
      obtain ⟨q,hq,hmono⟩ := select_firsts k D M (by omega) C le_rfl (fun f => χ (f ∘ E)) hcol
      exact ⟨q ∘ E,hq.comp hE,fun f g hf hg => hmono f g hf hg⟩

theorem primrec_dualBudget : Primrec (fun p : ℕ × ℕ × ℕ => dualBudget p.1 p.2.1 p.2.2) :=
  primrec_firstsBudget.comp (Primrec.fst.pair ((Primrec.succ.comp
    (primrec_ramseyBudget.comp ((Primrec.pred.comp Primrec.fst).pair
      ((Primrec.pred.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))))).pair
      (Primrec.snd.comp Primrec.snd)))

open ArithmeticLayer in
theorem layer_dualBudget : ArithmeticLayer 3 (fun p : ℕ × ℕ × ℕ => dualBudget p.1 p.2.1 p.2.2) :=
  layer_firstsBudget.comp (fst.pair ((layer_ramseyBudget.lift.lift.comp
    ((natPred.comp fst).pair ((natPred.comp (fst.comp snd)).pair (snd.comp snd)))).succ.pair
      (snd.comp snd)))

end Dual
end Equipartitions
