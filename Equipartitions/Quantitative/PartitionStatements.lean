module

public import Equipartitions.Quantitative.PartitionBounds

/-! # The uniform bounds in Theorem 4, item 2 -/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions

private theorem ramseyStep_mono (c : ℕ) (hc : 0 < c) : Monotone (ramseyStep c) := by
  intro m n h
  unfold ramseyStep
  have hh : c^(2^m) ≤ c^(2^n) :=
    Nat.pow_le_pow_right hc (Nat.pow_le_pow_right (by decide) h)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right hh 1) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) h)

private theorem dualBudget_target_mono (k c : ℕ) (hk : 0 < k) (hc : 0 < c) :
    Monotone (fun D => Dual.dualBudget k D c) := by
  intro D E h
  unfold Dual.dualBudget
  have hr : ramseyBudget (k-1) (D-1) c ≤ ramseyBudget (k-1) (E-1) c :=
    (ramseyStep_mono c hc).iterate _ (Nat.sub_le_sub_right h _)
  let t := ramseyBudget (k-1) (D-1) c+1
  let u := ramseyBudget (k-1) (E-1) c+1
  have htu : t ≤ u := Nat.add_le_add_right hr 1
  have hpow : c^(k^t) ≤ c^(k^u) := Nat.pow_le_pow_right hc (Nat.pow_le_pow_right hk htu)
  exact ((Dual.firstsStep_mono.iterate t) (max_le_max le_rfl (max_le_max le_rfl hpow))).trans
    (Function.monotone_iterate_of_id_le Dual.firstsStep_self htu _)

private theorem tailCeiling_mono (T c : ℕ) (hc : 0 < c) : Monotone (fun d => tailCeiling d T c) := by
  intro d e h
  let x := d*T
  let y := e*T
  have hxy : x ≤ y := Nat.mul_le_mul_right T h
  have hpow : x^x ≤ y^y := by
    by_cases hz : y = 0
    · have h'x : x = 0 := by omega
      rw [h'x,hz]
    exact (Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right (by omega) hxy)
  exact max_le_max (Nat.mul_le_mul_left 2 hxy) (max_le_max hpow (Nat.pow_le_pow_right hc hpow))

theorem weightedBudget_target_mono (k T c : ℕ) (hk : 0 < k) (hc : 0 < c) :
    Monotone (fun s => weightedBudget k s T c) := by
  intro s t h
  have hc' : 0 < c^(T^k) := Nat.pow_pos hc
  have hd := dualBudget_target_mono k (c^(T^k)) hk hc' h
  have hy := tailCeiling_mono T c hc hd
  exact Nat.add_le_add_right (uniformActionBudget_mono hy hy hy hy hy) 2

/-- All-profile theorem in terms of actual class sizes, with its uniform
primitive-recursive length bound. -/
theorem profileCoarsenings_bounded (k D : ℕ) (hk : 0 < k)
    (hle : k ≤ D) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, D < n ∧ D ∣ n ∧ n ≤ weightedBudget k D D (Fintype.card C) ∧
      ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin D) n, Rigid P ∧ Uniform P ∧
        ∀ F G : Word (Fin k) n, Rigid F → Rigid G →
          (∀ i j, P i = P j → F i = F j) → (∀ i j, P i = P j → G i = G j) →
          content F = content G → χ F = χ G := by
  obtain ⟨n,hn,hd,hB,H⟩ := weightedProfiles_bounded hk hle (T:=D)
    (fun _ => 1) (fun _ => by decide) (by simp) C
  refine ⟨n,hn,hd,hB,fun χ => ?_⟩
  obtain ⟨P,hP,hpr,h⟩ := H χ
  refine ⟨P,hP,fun a b => ?_,fun F G hF hG hf hg e => ?_⟩
  · apply Nat.mul_left_cancel (hk.trans_le hle)
    exact (hpr a).trans (hpr b).symm
  obtain ⟨f,rf,rfl⟩ := hP.factor hF hf
  obtain ⟨g,rg,rfl⟩ := hP.factor hG hg
  apply h f g rf rg
  funext a
  apply Nat.mul_left_cancel (show 0 < n by omega)
  rw [← hpr.merger,← hpr.merger,e]

/-- Theorem 2, the equipartition Ramsey conclusion with its numerical
bound. -/
theorem homogeneous_bounded (k m : ℕ) (hk : 0 < k)
    (hm : 0 < m) (hkm : k ∣ m) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, m < n ∧ m ∣ n ∧ n ≤ weightedBudget k m m (Fintype.card C) ∧
      ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin m) n, Rigid P ∧ Uniform P ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          Uniform (f ∘ P) → Uniform (g ∘ P) → χ (f ∘ P) = χ (g ∘ P) := by
  obtain ⟨n,hn,hd,hB,H⟩ := profileCoarsenings_bounded k m hk (Nat.le_of_dvd hm hkm) C
  refine ⟨n,hn,hd,hB,fun χ => ?_⟩
  obtain ⟨P,hP,hU,h⟩ := H χ
  refine ⟨P,hP,hU,fun f g hf hg hu hv => ?_⟩
  apply h _ _ (hf.comp hP) (hg.comp hP)
    (fun i j e => congrArg f e) (fun i j e => congrArg g e)
  exact funext fun a => Nat.mul_left_cancel hk ((hu.size a).trans (hv.size a).symm)

/-- Theorem 3's two-profile corollary has a bound depending only on the
colour arity, common denominator, and number of colours; the output
arity is bounded by the common denominator. -/
theorem twoProfiles_bounded {k m D : ℕ} (hk : 0 < k)
    (hkm : k ≤ m) (ρ : Fin k → ℕ) (σ : Fin m → ℕ) (hs : ∀ i, 0 < σ i)
    (ht : ∑ i, σ i = D) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, m < n ∧ D ∣ n ∧ n ≤ weightedBudget k D D (Fintype.card C) ∧
      ∀ χ : Word (Fin k) n → C,
      ∃ E : Word (Fin m) n, Rigid E ∧ HasProfile E D σ ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          HasProfile (f ∘ E) D ρ → HasProfile (g ∘ E) D ρ →
          χ (f ∘ E) = χ (g ∘ E) := by
  have hmD : m ≤ D := by
    calc
      m = ∑ _i : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ i, σ i := Finset.sum_le_sum fun i _ => hs i
      _ = D := ht
  obtain ⟨n,hn,hd,hB,H⟩ := weightedProfiles_bounded hk hkm σ hs ht C
  refine ⟨n,hn,hd,hB.trans (weightedBudget_target_mono k D _ hk Fintype.card_pos hmD),fun χ => ?_⟩
  obtain ⟨P,hP,hpr,h⟩ := H χ
  refine ⟨P,hP,hpr,fun f g hf hg hu hv => h f g hf hg ?_⟩
  funext a
  apply Nat.mul_left_cancel (show 0 < n by omega)
  rw [← hpr.merger,← hpr.merger,hu a,hv a]

/-- The single three-argument bound used in both Theorems 2 and 3. -/
def partitionBudget (k D c : ℕ) : ℕ := weightedBudget k D D c

theorem primrec_partitionBudget :
    Primrec (fun p : ℕ × ℕ × ℕ => partitionBudget p.1 p.2.1 p.2.2) := by
  let f (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (p.1,p.2.1,p.2.1,p.2.2)
  have hf : Primrec f := Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))
  change Primrec ((fun p : ℕ × ℕ × ℕ × ℕ => weightedBudget p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ f)
  exact primrec_weightedBudget.comp hf

open ArithmeticLayer in
theorem layer_partitionBudget :
    ArithmeticLayer 3 (fun p : ℕ × ℕ × ℕ => partitionBudget p.1 p.2.1 p.2.2) := by
  let f (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (p.1,p.2.1,p.2.1,p.2.2)
  have hf : ArithmeticLayer 3 f := fst.pair ((fst.comp snd).pair ((fst.comp snd).pair (snd.comp snd)))
  change ArithmeticLayer 3 ((fun p : ℕ × ℕ × ℕ × ℕ => weightedBudget p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ f)
  exact layer_weightedBudget.comp hf

end Equipartitions
