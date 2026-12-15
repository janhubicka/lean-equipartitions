module

public import Equipartitions.Quantitative.DualRamsey

/-! # Uniform quantitative weighted partition theorem

Combine the bounded ordinary dual Ramsey theorem with the one
prescribed-density tail completion. No further recursion is needed.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions

private theorem rankTransfer_self (n c : ℕ) : c ≤ rankTransfer n c := by
  have hp : 1 ≤ rankScale n := by unfold rankScale; omega
  have hh : c ≤ rankScale n * (c+2*rankScale n+5) := by
    simpa using Nat.mul_le_mul hp (show c ≤ c+2*rankScale n+5 by omega)
  unfold rankTransfer
  omega

theorem rankBudget_mono : Monotone rankBudget := by
  apply monotone_nat_of_le_succ
  intro n
  rw [rankBudget]
  have h := rankTransfer_self n (rankBudget n)
  unfold rankStep
  omega

theorem regularRank_mono : Monotone regularRank := fun _ _ h =>
  rankBudget_mono (Nat.sub_le_sub_right h 1)

private theorem rankedBudget_pos (c s : ℕ) : 1 ≤ rankedBudget c s :=
  (le_max_left _ _).trans (iterate_step_self c _)

/-- Increasing any numerical input to the uniform prescribed-density
bound can only increase the bound. -/
theorem uniformActionBudget_mono {r a Q ℓ k r' a' Q' ℓ' k' : ℕ}
    (hr : r ≤ r') (ha : a ≤ a') (hQ : Q ≤ Q') (hℓ : ℓ ≤ ℓ') (hk : k ≤ k') :
    uniformActionBudget r a Q ℓ k ≤ uniformActionBudget r' a' Q' ℓ' k' := by
  let c := regularRank r
  let c' := regularRank r'
  let U := rankedBudget c 1
  let U' := rankedBudget c' 1
  have hc : c ≤ c' := regularRank_mono hr
  have hU : U ≤ U' := rankedBudget_mono hc le_rfl
  have hj : uniformIterations r a Q ≤ uniformIterations r' a' Q' :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hQ ha)
      (Nat.add_le_add_right (Nat.add_le_add ha hr) 1)) hU
  let j := uniformIterations r a Q
  let j' := uniformIterations r' a' Q'
  have hd : c+j*(c+2*r+2) ≤ c'+j'*(c'+2*r'+2) :=
    Nat.add_le_add hc (Nat.mul_le_mul hj (Nat.add_le_add_right (Nat.add_le_add hc (Nat.mul_le_mul_left 2 hr)) 2))
  have he : 1+a*(c+j*(c+2*r+2)+a+r+5) ≤ 1+a'*(c'+j'*(c'+2*r'+2)+a'+r'+5) :=
    Nat.add_le_add_left (Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hd ha) hr) 5)) 1
  have hp : U^((j+1)*a) ≤ U'^((j'+1)*a') :=
    (Nat.pow_le_pow_left hU _).trans (Nat.pow_le_pow_right (rankedBudget_pos _ _)
      (Nat.mul_le_mul (Nat.add_le_add_right hj 1) ha))
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.add_le_add_right hk 1) ha) (Nat.mul_le_mul hQ hp)) (rankedBudget_mono he hℓ)) hr

/-- All input sizes to tail stabilization are bounded by this elementary
ceiling. The denominator bound uses the unreduced fraction. -/
def tailCeiling (d T c : ℕ) : ℕ :=
  let x := d*T
  max (2*x) (max (x^x) (c^(x^x)))

def weightedBudget (k s T c : ℕ) : ℕ :=
  let d := Dual.dualBudget k s (c^(T^k))
  let y := tailCeiling d T c
  uniformActionBudget y y y y y + 2

/-- The bounded analogue of the tail input in Partite.lean. -/
theorem tailInput_bounded (d : ℕ) [NeZero d] (J K C : Type)
    [Fintype J] [Nonempty J] [Fintype K] [Fintype C] [Nonempty C] :
    let α : ℚ := Fintype.card J / ((d : ℚ) + Fintype.card J)
    ∃ n : ℕ, d < n ∧ n ≤ uniformActionBudget (Fintype.card J).factorial
      (d^(Fintype.card J)) α.den (Fintype.card C^(Fintype.card K^d)) d ∧
      TailInputAt d n J K C := by
  classical
  let : MulAction (Equiv.Perm J) (J → Fin d) := wordAction J (Fin d)
  let α : ℚ := Fintype.card J / ((d : ℚ) + Fintype.card J)
  have dp : 0 < d := NeZero.pos _
  have hp : 0 < α := by unfold α; positivity
  have ha : α < 1 := (div_lt_one (by positivity : 0 < (d:ℚ) + Fintype.card J)).mpr
    (by
      have : (0:ℚ) < d := by positivity
      linarith)
  obtain ⟨n,h,hB,H⟩ := prescribedDensity_uniform_bounded (Equiv.Perm J) (J → Fin d) α hp ha
    _ d (Fintype.card_pos (α:=(Fin d → K) → C))
  exact ⟨n,h,by simpa [Fintype.card_perm] using hB,H⟩

set_option maxHeartbeats 1000000 in
/-- The actual weighted partition witness, bounded uniformly in the
input/output arities, weight denominator and number of colours. -/
theorem weightedProfiles_bounded {k s T : ℕ} (hk : 0 < k) (hks : k ≤ s)
    (σ : Fin s → ℕ) (hs : ∀ i, 0 < σ i) (hTsum : ∑ i, σ i = T)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, s < n ∧ T ∣ n ∧ n ≤ weightedBudget k s T (Fintype.card C) ∧
      ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∀ f g : Fin s → Fin k, Rigid f → Rigid g →
          weightedContent σ f = weightedContent σ g →
          χ (f ∘ P) = χ (g ∘ P) := by
  classical
  have hsT : s ≤ T := by
    calc
      s = ∑ _i : Fin s, (1 : ℕ) := by simp
      _ ≤ ∑ i, σ i := Finset.sum_le_sum fun i _ => hs i
      _ = T := hTsum
  by_cases h : T = 1
  · have Hs : s = 1 := by omega
    have Hk : k = 1 := by omega
    rw [h] at hTsum ⊢
    subst s; subst k
    refine ⟨2,by decide,one_dvd _,by exact Nat.le_add_left 2 _,fun _ => ⟨fun _ => 0,⟨?_,?_⟩,?_,?_⟩⟩
    · exact fun a => ⟨0,Subsingleton.elim _ _⟩
    · intro i j h; exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ h)).elim
    · intro i
      have hh : σ i = 1 := by simpa [Subsingleton.elim i 0] using hTsum
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [hh,content,count]
    · intro f g _ _ _; rw [show f = g from funext fun i => Subsingleton.elim _ _]
  have hT : 1 < T := by omega
  let : Nonempty (Fin T) := ⟨⟨0,by omega⟩⟩
  let B := Fin k → Fin T
  obtain ⟨d,hd,hdB,H⟩ := Dual.dualRamsey_bounded k s hk hks (B → C)
  let c := Fintype.card C
  let D := Dual.dualBudget k s (c^(T^k))
  have hD : d ≤ D := by simpa [D,c,B] using hdB
  have dp : 0 < d := hk.trans_le (hks.trans hd)
  let : NeZero d := ⟨dp.ne'⟩
  let J := Fin d × Fin (T-1)
  let : Nonempty J := ⟨(0,⟨0,by omega⟩)⟩
  let j := Fintype.card J
  have hj : j = d*(T-1) := by simp [j,J]
  let α : ℚ := (j:ℚ)/((d:ℚ)+j)
  have hjp : 0 < j := Fintype.card_pos
  obtain ⟨n,hn,hnB,W⟩ := tailInput_bounded d J (Fin k) C
  obtain ⟨hN,hdiv,H'⟩ := weightedProfiles_from_density hk hks σ hs hTsum C hT hd hn H W
  let x := D*T
  let y := tailCeiling D T c
  have hdx : d ≤ x := hD.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hx : 1 ≤ x := dp.trans_le hdx
  have hjx : j ≤ x := by rw [hj]; exact Nat.mul_le_mul hD (by omega)
  have hxxy : x^x ≤ y := (le_max_left _ _).trans (le_max_right _ _)
  have hxy : x ≤ y := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (le_max_left _ _)
  have hr : j.factorial ≤ y := by
    exact ((Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hjx _).trans (Nat.pow_le_pow_right hx hjx))).trans hxxy
  have ha : d^j ≤ y := by
    exact ((Nat.pow_le_pow_left hdx _).trans (Nat.pow_le_pow_right hx hjx)).trans hxxy
  have hQ : α.den ≤ y := by
    have he : α = Rat.divInt (j:ℤ) ((d+j:ℕ):ℤ) := by simp [α,Rat.divInt_eq_div,Nat.cast_add]
    have hden := Rat.den_dvd (j:ℤ) ((d+j:ℕ):ℤ)
    have hden' : α.den ∣ d+j := by rw [he]; exact_mod_cast hden
    exact (Nat.le_of_dvd (by omega : 0 < d+j) hden').trans
      ((show d+j ≤ 2*x by omega).trans (le_max_left _ _))
  have hℓ : c^(k^d) ≤ y := by
    have hpow : k^d ≤ x^x := (Nat.pow_le_pow_left ((hks.trans hd).trans hdx) _).trans
      (Nat.pow_le_pow_right hx hdx)
    exact (Nat.pow_le_pow_right Fintype.card_pos hpow).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hbound := uniformActionBudget_mono hr ha hQ hℓ (hdx.trans hxy)
  refine ⟨n,hN,hdiv,?_,H'⟩
  have hnB' : n ≤ uniformActionBudget j.factorial (d^j) α.den (c^(k^d)) d := by
    simpa [j,α,c] using hnB
  exact hnB'.trans (hbound.trans (by change uniformActionBudget y y y y y ≤ uniformActionBudget y y y y y+2; omega))

theorem primrec_weightedBudget :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => weightedBudget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := ℕ × ℕ × ℕ × ℕ
  have hk : Primrec (fun p : P => p.1) := Primrec.fst
  have hs : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hT : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec (fun p : P => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd := Dual.primrec_dualBudget.comp (hk.pair (hs.pair (primrec_pow.comp hc (primrec_pow.comp hT hk))))
  have hx := Primrec.nat_mul.comp hd hT
  have hy := Primrec.nat_max.comp (Primrec.nat_mul.comp (Primrec.const 2) hx)
    (Primrec.nat_max.comp (primrec_pow.comp hx hx)
      (primrec_pow.comp hc (primrec_pow.comp hx hx)))
  exact Primrec.nat_add.comp (primrec_uniformActionBudget.comp
    (hy.pair (hy.pair (hy.pair (hy.pair hy))))) (Primrec.const 2)

open ArithmeticLayer in
theorem layer_weightedBudget :
    ArithmeticLayer 3 (fun p : ℕ × ℕ × ℕ × ℕ => weightedBudget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := ℕ × ℕ × ℕ × ℕ
  have hk : ArithmeticLayer 3 (fun p : P => p.1) := .fst
  have hs : ArithmeticLayer 3 (fun p : P => p.2.1) := fst.comp snd
  have hT : ArithmeticLayer 3 (fun p : P => p.2.2.1) := fst.comp (snd.comp snd)
  have hc : ArithmeticLayer 3 (fun p : P => p.2.2.2) := snd.comp (snd.comp snd)
  have hd := Dual.layer_dualBudget.comp (hk.pair (hs.pair (hc.pow (hT.pow hk))))
  have hx := hd.mul hT
  have hy := ((natConst 2).mul hx).max ((hx.pow hx).max (hc.pow (hx.pow hx)))
  exact (layer_uniformActionBudget.lift.comp (hy.pair (hy.pair (hy.pair (hy.pair hy))))).add (.natConst 2)

end Equipartitions
