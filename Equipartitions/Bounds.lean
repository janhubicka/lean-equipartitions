module

public import Equipartitions.WeightedProfiles
public import Equipartitions.HalesJewett.Amplification
public import Mathlib.Computability.Primrec.Basic

/-! # Quantitative ingredients

The declarations here certify numerical operations used in the length bounds.
The exact witness reductions are `binary_at`, `prescribed_at_exact`,
`tailStabilization_at` and `weightedProfiles_at`. These results do not
yet certify the uniform Grzegorczyk-hierarchy estimate.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions

/-- Bernoulli's estimate in the reciprocal form needed for amplification. -/
theorem amplification_loss_le {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (j : ℕ) :
    (1-ε)^j ≤ 1/(1+(j:ℚ)*ε) := by
  have hn : 0 ≤ 1-ε := by linarith
  have hpos (j : ℕ) : 0 < 1+(j:ℚ)*ε := by positivity
  induction j with
  | zero => norm_num
  | succ j ih =>
    apply (le_div_iff₀ (hpos (j+1))).2
    have H := (le_div_iff₀ (hpos j)).1 ih
    rw [pow_succ, Nat.cast_succ]
    have hstep : (1-ε)*(1+((j:ℚ)+1)*ε) ≤ 1+(j:ℚ)*ε := by
      have hh : 0 ≤ ((j:ℚ)+1)*ε^2 := by positivity
      nlinarith
    calc
      (1-ε)^j * (1-ε) * (1+((j:ℚ)+1)*ε) =
          (1-ε)^j * ((1-ε)*(1+((j:ℚ)+1)*ε)) := by ring
      _ ≤ (1-ε)^j * (1+(j:ℚ)*ε) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hn _)
      _ ≤ 1 := H

/-- Explicit iteration count for obtaining the required orbitwise density gap,
given a reciprocal lower bound 1/U on the initial density. -/
theorem amplification_gap (Q q B U : ℕ) (hQ : 0 < Q) (hB : 0 < B) (hU : 0 < U)
    {ε : ℚ} (he : 1/(U:ℚ) ≤ ε) (h1 : ε ≤ 1) :
    (B : ℚ) * (1 - (1-(1-ε)^(Q*q*B*U))^q) < 1/(Q:ℚ) := by
  let j := Q*q*B*U
  have hU' : (0:ℚ) < U := by positivity
  have hQ' : (0:ℚ) < Q := by positivity
  have hB' : (0:ℚ) < B := by positivity
  have hε : 0 < ε := (div_pos (by norm_num) hU').trans_le he
  have h0 : 0 ≤ 1-ε := by linarith
  have ht0 : 0 ≤ (1-ε)^j := pow_nonneg h0 _
  have ht1 : (1-ε)^j ≤ 1 := pow_le_one₀ h0 (by linarith)
  have hl := one_sub_pow_le_mul ht0 ht1 q
  have hp := amplification_loss_le hε.le h1 j
  have hpos : 0 < 1+(j:ℚ)*ε := by positivity
  have hu := (div_le_iff₀ hU').1 he
  have hmul : (Q:ℚ)*q*B ≤ (j:ℚ)*ε := by
    dsimp [j]
    push_cast
    calc
      (Q:ℚ)*q*B = ((Q:ℚ)*q*B)*1 := by ring
      _ ≤ ((Q:ℚ)*q*B)*(ε*U) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
  change (B : ℚ) * (1 - (1-(1-ε)^j)^q) < 1/(Q:ℚ)
  calc
    _ ≤ (B:ℚ) * (q * (1-ε)^j) := mul_le_mul_of_nonneg_left hl hB'.le
    _ ≤ (B:ℚ) * (q * (1/(1+(j:ℚ)*ε))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hB'.le
    _ < 1/(Q:ℚ) := by
      rw [mul_one_div, ← mul_div_assoc]
      apply (div_lt_div_iff₀ hpos hQ').2
      nlinarith


/-- Reduced denominators can only decrease when multiplying fractions. -/
theorem rat_den_mul_le (x y : ℚ) : (x*y).den ≤ x.den*y.den := by
  apply Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos)
  exact ⟨_, Rat.den_mul_den_eq_den_mul_gcd x y⟩

theorem rat_den_pow_le (x : ℚ) (j : ℕ) : (x^j).den ≤ x.den^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ x.den]
    exact (rat_den_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

/-- A positive rational with denominator at most U is at least 1/U. -/
theorem reciprocal_den_le {ε : ℚ} (hε : 0 < ε) {U : ℕ} (hU : ε.den ≤ U) :
    1/(U:ℚ) ≤ ε := by
  have hnum := Rat.num_pos.mpr hε
  have hp : (0:ℚ) < ε.den := by exact_mod_cast ε.den_pos
  have hU' : (0:ℚ) < U := hp.trans_le (by exact_mod_cast hU)
  calc
    1/(U:ℚ) ≤ 1/(ε.den:ℚ) := by
      exact (div_le_div_iff₀ hU' hp).2 (by simpa only [one_mul] using (show (ε.den:ℚ) ≤ U by exact_mod_cast hU))
    _ ≤ (ε.num:ℚ)/ε.den := (div_le_div_iff_of_pos_right hp).2 (by exact_mod_cast hnum)
    _ = ε := Rat.num_div_den ε

/-- The gap to one is bounded below by the reciprocal denominator. -/
theorem reciprocal_den_le_gap {α : ℚ} (ha : α < 1) :
    1/(α.den:ℚ) ≤ 1-α := by
  have h := reciprocal_den_le (sub_pos.mpr ha) (U:=α.den) (by simp)
  exact h

/-- Denominator and gap control for the explicit amplified orbit density,
including all finite actions. The lengths of the amplification witnesses
are deliberately not estimated by this statement. -/
theorem quantitative_orbit_density {G A : Type*} [Group G] [Fintype G]
    [Fintype A] [MulAction G A] {ε α : ℚ}
    (h : Insensitive (fun g x : G => g*x) ⊤ ε) (ha : α < 1)
    (U : ℕ) (hU : ε.den ≤ U) :
    let q := Nat.card (Quotient (MulAction.orbitRel G A))
    let B := Fintype.card A + Fintype.card G + 1
    let j := α.den*q*B*U+1
    let γ := (1-(1-ε)^j)^q
    Insensitive (actionFamily G A) (MulAction.orbitRel G A) γ ∧
      (B:ℚ)*(1-γ) < 1-α ∧ γ.den ≤ U^(j*q) := by
  dsimp only
  let q := Nat.card (Quotient (MulAction.orbitRel G A))
  let B := Fintype.card A + Fintype.card G + 1
  let j := α.den*q*B*U
  have hUp := ε.den_pos.trans_le hU
  have hE := reciprocal_den_le h.1 hU
  have h0 : 0 ≤ 1-ε := by linarith [h.2.1]
  have h1 : 1-ε ≤ 1 := by linarith [h.1]
  have hh := amplification_gap α.den q B U α.den_pos (by dsimp [B]; omega) hUp hE h.2.1
  have hp : (1-ε)^(j+1) ≤ (1-ε)^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg h0 _) h1
  have hγ : (1-(1-ε)^j)^q ≤ (1-(1-ε)^(j+1))^q :=
    pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (by linarith) _
  change Insensitive (actionFamily G A) (MulAction.orbitRel G A) ((1-(1-ε)^(j+1))^q) ∧
    (B:ℚ)*(1-(1-(1-ε)^(j+1))^q) < 1-α ∧
    ((1-(1-ε)^(j+1))^q).den ≤ U^((j+1)*q)
  refine ⟨(h.amplify_iterate j).transfer,?_,?_⟩
  · have hh' : (B:ℚ)*(1-(1-(1-ε)^j)^q) < 1/(α.den:ℚ) := hh
    exact ((mul_le_mul_of_nonneg_left (sub_le_sub_left hγ 1) (by positivity : 0 ≤ (B:ℚ))).trans_lt hh').trans_le
      (reciprocal_den_le_gap ha)
  · calc
      _ ≤ (1-(1-ε)^(j+1)).den^q := rat_den_pow_le _ _
      _ ≤ (U^(j+1))^q := by
        apply Nat.pow_le_pow_left
        rw [Rat.ofNat_sub_den]
        exact (rat_den_pow_le _ _).trans (by
          rw [Rat.ofNat_sub_den]; exact Nat.pow_le_pow_left hU _)
      _ = _ := (Nat.pow_mul _ _ _).symm

/-- The arithmetic functions in the elementary/base steps are primitive
recursive, as defined in mathlib (not a custom computability predicate). -/
theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_binary_length : Primrec (fun ℓ : ℕ => 2^(ℓ+1)) :=
  primrec_pow.comp (Primrec.const 2) Primrec.succ

/-- The length in `prescribed_at_exact`, on coded tuples. -/
theorem primrec_padding_length :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      (p.1+1)*p.2.1*p.2.2.1*p.2.2.2.1*p.2.2.2.2) := by
  apply Primrec.nat_mul.comp
  · apply Primrec.nat_mul.comp
    · apply Primrec.nat_mul.comp
      · exact Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      · exact Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    · exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  · exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

/-- The vector-colour palette in the tail reduction. -/
theorem primrec_tail_colors :
    Primrec (fun p : ℕ × ℕ × ℕ => p.1 ^ (p.2.1 ^ p.2.2)) :=
  primrec_pow.comp Primrec.fst
    (primrec_pow.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- The palette in the fixed-arity completion really has ℓ^{T^k}
entries: a positive mass is encoded by its predecessor in Fin T. -/
theorem profile_palette_card (k T : ℕ) (C : Type) [Fintype C] :
    Fintype.card (((Fin k → Fin T) → C)) = Fintype.card C ^ (T^k) := by
  classical
  simp

theorem tail_palette_card (d : ℕ) (K C : Type) [DecidableEq K] [Fintype K] [Fintype C] :
    Fintype.card ((Fin d → K) → C) = Fintype.card C ^ (Fintype.card K ^ d) := by
  classical
  simp

/-- The quantitative iteration count, allowing one extra step for empty
orbits as in `quantitative_orbit_density`. -/
theorem primrec_amplification_steps :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => p.1*p.2.1*p.2.2.1*p.2.2.2+1) :=
  Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

/-- Iteration of one fixed primitive-recursive majorant remains primitive
recursive even when the number of calls depends on the original input. -/
theorem primrec_budget_iteration {F t x : ℕ → ℕ}
    (hF : Primrec F) (ht : Primrec t) (hx : Primrec x) :
    Primrec (fun n => F^[t n] (x n)) :=
  Primrec.nat_iterate ht hx (hF.comp₂ Primrec₂.right)

open VariableWord

/-- A common numerical majorant for the rectangular product construction.
The one-word majorant B only needs to bound permissible lengths. -/
def productBudget (B : ℕ → ℕ) (Z K P k : ℕ) : ℕ :=
  (fun a => a * B (P ^ (Z ^ (K*a))))^[k] 1

/-- The majorant really bounds common witness lengths, not merely an
unrelated primitive-recursive numerical expression. -/
theorem products_bounded {X A F : Type} [Fintype X] [Fintype A] [Nonempty X]
    [Nonempty A] {family : F → X → A} {R : Setoid X} {ε : ℚ}
    (B : ℕ → ℕ) (hmono : Monotone B)
    (base : ∀ ℓ : ℕ, 0 < ℓ → ∃ b : ℕ, 0 < b ∧ b ≤ B ℓ ∧
      ∀ χ : Word A b → Fin ℓ, ∃ w : VariableWord A F b, density w = ε ∧
        ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y))
    (K P k : ℕ) (hk : k ≤ K) :
    ∀ (C : Type) [Fintype C] [Nonempty C],
    Fintype.card C ^ (Fintype.card X ^ k) ≤ P →
    ∃ n : ℕ, 0 < n ∧ n ≤ productBudget B (Fintype.card A) K P k ∧
      ∀ χ : (Fin k → Word A n) → C,
        ∃ w : Fin k → VariableWord A F n,
          (∀ i, density (w i) = ε) ∧
          ∀ xs ys : Fin k → X, (∀ i, R.r (xs i) (ys i)) →
            χ (fun i => eval family (w i) (xs i)) = χ (fun i => eval family (w i) (ys i)) := by
  classical
  induction k with
  | zero =>
    intro C _ _ _
    refine ⟨1,by omega,by simp [productBudget],fun χ =>
      ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun xs ys _ => ?_⟩⟩
    congr 1
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro C _ _ hP
    have hX : 0 < Fintype.card X := Fintype.card_pos
    have hA : 0 < Fintype.card A := Fintype.card_pos
    have hC : 0 < Fintype.card C := Fintype.card_pos
    have hCP : Fintype.card C ≤ P :=
      (Nat.le_pow (Nat.pow_pos hX)).trans hP
    have hP' : Fintype.card (X → C) ^ (Fintype.card X ^ k) ≤ P := by
      rw [Fintype.card_fun, ← Nat.pow_mul, mul_comm, ← pow_succ]
      exact hP
    obtain ⟨a,ha,hab,hprev⟩ := ih (by omega) (X → C) hP'
    let D := (Fin k → Word A a) → C
    let ℓ := Fintype.card D
    let e := Fintype.equivFin D
    have hℓ : ℓ = Fintype.card C ^ (Fintype.card A ^ (k*a)) := by
      simp [ℓ,D,← Nat.pow_mul,mul_comm]
    obtain ⟨b,hb,hbB,H⟩ := base ℓ (by rw [hℓ]; positivity)
    have hlast (χ : Word A b → D) :
        ∃ w : VariableWord A F b, density w = ε ∧
          ∀ x y, R.r x y → χ (eval family w x) = χ (eval family w y) := by
      obtain ⟨w,hw,H'⟩ := H (e ∘ χ)
      exact ⟨w,hw,fun x y hxy => e.injective (H' x y hxy)⟩
    refine ⟨a*b,Nat.mul_pos ha hb,?_,products_step k a b ha hb C hprev hlast⟩
    let A₀ := productBudget B (Fintype.card A) K P k
    have hℓB : ℓ ≤ P ^ (Fintype.card A ^ (K*A₀)) := by
      rw [hℓ]
      exact (Nat.pow_le_pow_left hCP _).trans
        (Nat.pow_le_pow_right (hC.trans_le hCP)
          (Nat.pow_le_pow_right hA (Nat.mul_le_mul (by omega : k ≤ K) hab)))
    calc
      a*b ≤ A₀ * B (P ^ (Fintype.card A ^ (K*A₀))) :=
        Nat.mul_le_mul hab (hbB.trans (hmono hℓB))
      _ = productBudget B (Fintype.card A) K P (k+1) := by
        simp only [productBudget,A₀,Function.iterate_succ_apply']

/-- Primitive recursiveness of the actual product majorant, uniformly in
alphabet size, number of factors, and initial palette bound. -/
theorem primrec_productBudget {B : ℕ → ℕ} (hB : Primrec B) :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ =>
      productBudget B p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold productBudget
  apply Primrec.nat_iterate
  · exact Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  · exact Primrec.const 1
  · apply Primrec.nat_mul.comp₂ Primrec₂.right
    apply hB.comp₂
    apply primrec_pow.comp₂ (Primrec.fst.comp₂ (Primrec.snd.comp₂ (Primrec.snd.comp₂ Primrec₂.left)))
    apply primrec_pow.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
    exact Primrec.nat_mul.comp₂
      (Primrec.fst.comp₂ (Primrec.snd.comp₂ Primrec₂.left)) Primrec₂.right

/-- Unconditional primitive-recursive product bound for the binary
projection family. The returned length is at most the majorant. -/
theorem binary_products_bounded (k ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ productBudget (fun l => 2^(l+1)) 2 k (ℓ^(2^k)) k ∧
      ∀ χ : (Fin k → Word Bool n) → Fin ℓ,
        ∃ w : Fin k → VariableWord Bool Bool n,
          (∀ i, density (w i) = 1/2) ∧
          ∀ xs ys : Fin k → Bool,
            χ (fun i => eval binaryFamily (w i) (xs i)) =
            χ (fun i => eval binaryFamily (w i) (ys i)) := by
  let : Nonempty (Fin ℓ) := ⟨⟨0,hℓ⟩⟩
  have H := products_bounded (R := (⊤ : Setoid Bool)) (family := binaryFamily) (ε := 1/2)
    (fun l => 2^(l+1)) (fun a b hab => Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right hab 1))
    (fun l _ => ⟨2^(l+1),by positivity,le_rfl,fun χ => by
      obtain ⟨w,hw,hc⟩ := binary_at l χ
      exact ⟨w,hw,fun x y _ => hc x y⟩⟩)
    k (ℓ^(2^k)) k le_rfl (Fin ℓ) (by simp)
  obtain ⟨n,hn,hN,H'⟩ := H
  refine ⟨n,hn,by simpa using hN,fun χ => ?_⟩
  obtain ⟨w,hw,hc⟩ := H' χ
  exact ⟨w,hw,fun xs ys => hc xs ys (fun _ => trivial)⟩

/-- Uniform primitive-recursiveness of the binary product witness majorant. -/
theorem primrec_binary_product_bound :
    Primrec (fun p : ℕ × ℕ => productBudget (fun l => 2^(l+1)) 2 p.1 (p.2^(2^p.1)) p.1) :=
  (primrec_productBudget primrec_binary_length).comp
    ((Primrec.const 2).pair (Primrec.fst.pair
      ((primrec_pow.comp Primrec.snd (primrec_pow.comp (Primrec.const 2) Primrec.fst)).pair Primrec.fst)))

/-- The palette sizes and the actual prescribed-density witness at length n
suffice for the fixed-arity weighted theorem, with exactly the same n. -/
theorem weightedProfiles_from_density {k s T d n : ℕ} (hk : 0 < k) (hks : k ≤ s)
    (σ : Fin s → ℕ) (hs : ∀ i, 0 < σ i) (hTsum : ∑ i, σ i = T)
    (C : Type) [Fintype C] [Nonempty C] (hT : 1 < T) (hd : s ≤ d) (hn : d < n)
    (H : ∀ χ : Word (Fin k) d → ((Fin k → Fin T) → C),
      ∃ E : Word (Fin s) d, Rigid E ∧
        ∀ f g : Fin s → Fin k, Rigid f → Rigid g → χ (f ∘ E) = χ (g ∘ E))
    (W : TailInputAt d n (Fin d × Fin (T-1)) (Fin k) C) :
    s < n ∧ T ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∀ f g : Fin s → Fin k, Rigid f → Rigid g →
          weightedContent σ f = weightedContent σ g →
          χ (f ∘ P) = χ (g ∘ P) := by
  have dp := hk.trans_le (hks.trans hd)
  let : NeZero d := ⟨dp.ne'⟩
  let : Nonempty (Fin d × Fin (T-1)) := ⟨(0,⟨0,by omega⟩)⟩
  apply weightedProfiles_at hk hks σ hs hTsum C hT hd hn H
  intro χ
  obtain ⟨π,hπ,hfix,hcol⟩ := tailStabilization_at d (Fin d × Fin (T-1)) (Fin k) C hn W χ
  exact ⟨π,hπ,hfix,fun f hf u v eq => hcol f u v (fun j => hf _) (fun j => hf _) eq⟩

end Equipartitions
