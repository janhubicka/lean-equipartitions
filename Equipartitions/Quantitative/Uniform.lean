module

public import Equipartitions.Quantitative.RankedPositive
public import Equipartitions.Quantitative.Prescribed

/-! # Uniform primitive-recursive prescribed-density bounds

The rank of a positive-density certificate is bounded solely by the group
cardinality. Amplification and transfer add rank rather than iterating
an evaluator of varying complexity. The final bound has only numerical
cardinality, density denominator, colour and prefix inputs.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

theorem primrec_rankScale : Primrec rankScale := by
  have hn := Primrec.succ.comp Primrec.succ
  have hp := primrec_pow.comp hn hn
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_pow.comp hp (Primrec.const 2)) hn)
    (Primrec.const 10)

theorem primrec_rankTransfer : Primrec₂ rankTransfer := by
  have hd : Primrec (fun p : ℕ×ℕ => rankScale p.1) := primrec_rankScale.comp Primrec.fst
  exact Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hd
    (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) hd))
      (Primrec.const 5)))

theorem primrec_rankIncrement : Primrec₂ rankIncrement := by
  have hd : Primrec (fun p : ℕ×ℕ => rankScale p.1) := primrec_rankScale.comp Primrec.fst
  have ht := primrec_rankTransfer.comp Primrec.fst primrec_rankTransfer
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) ht)
        (Primrec.nat_mul.comp hd (Primrec.nat_add.comp hd (Primrec.const 8))))
      (Primrec.nat_mul.comp (Primrec.const 10) hd)) (Primrec.const 20)

theorem primrec_rankStep : Primrec₂ rankStep := by
  have hn : Primrec (fun p : ℕ×ℕ => p.1+2) := (Primrec.succ.comp Primrec.succ).comp Primrec.fst
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hn primrec_rankIncrement))
        primrec_rankTransfer) hn) (Primrec.const 3)

theorem primrec_rankBudget : Primrec rankBudget := by
  apply (Primrec.nat_rec₁ 1 primrec_rankStep).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => change rankStep n _ = rankStep n _; rw [ih]

def regularRank (r : ℕ) : ℕ := rankBudget (r-1)

theorem primrec_regularRank : Primrec regularRank := primrec_rankBudget.comp Primrec.pred

theorem regular_uniform_primrec :
    ∃ B : ℕ → ℕ → ℕ, Primrec₂ B ∧
      ∀ (G : Type) [Group G] [Fintype G],
        ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 ∧ ε.den ≤ B (Fintype.card G) 1 ∧
          TaggedBound (fun g x : G => g*x) ⊤ ε (B (Fintype.card G)) := by
  refine ⟨fun r s => rankedBudget (regularRank r) s,
    primrec_rankedBudget.comp (primrec_regularRank.comp Primrec.fst) Primrec.snd, ?_⟩
  intro G _ _
  obtain ⟨ε,hε,H⟩ := ranked_regular_good G
  exact ⟨ε,hε,H.forget.density_le_one,H.bounded.den_le,H.bounded⟩

/-- Amplification is controlled by one more composition node with a fixed
inner certificate at each step. -/
theorem RankedExpr.amplify {G : Type} [Group G] [Fintype G]
    {ε β : ℚ} {c d : ℕ} (hβ : 0 < β)
    (outer : RankedExpr (fun g x : G => g*x) ⊤ β d)
    (inner : RankedExpr (fun g x : G => g*x) ⊤ ε c) :
    RankedExpr (fun g x : G => g*x) ⊤ (β+(1-β)*ε)
      (d+c+2*Fintype.card G+2) := by
  obtain ⟨a,ha,HA⟩ := outer
  obtain ⟨b,hb,HB⟩ := inner
  exact ⟨.compose (Fintype.card G+Fintype.card G) a b,
    by simp [LengthExpr.rank]; omega,HA.amplify hβ HB⟩

theorem RankedExpr.amplify_iterate {G : Type} [Group G] [Fintype G]
    {ε : ℚ} {c : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (h : RankedExpr (fun g x : G => g*x) ⊤ ε c) (j : ℕ) :
    RankedExpr (fun g x : G => g*x) ⊤ (1-(1-ε)^(j+1))
      (c+j*(c+2*Fintype.card G+2)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hpos : 0 < 1-(1-ε)^(j+1) := by
      have hh : (1-ε)^(j+1) ≤ 1-ε := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (by linarith) (pow_le_one₀ (by linarith) (by linarith))
      linarith
    have H := ih.amplify hpos h
    convert H using 1
    · rw [pow_succ (1-ε) (j+1)]; ring
    · rw [Nat.succ_mul]; omega

/-- Largest amplification count needed over actions with a letters. -/
def uniformIterations (r a Q : ℕ) : ℕ :=
  Q*a*(a+r+1)*rankedBudget (regularRank r) 1

/-- The uniform upper bound for Theorem 1. Its parameters are the group size,
alphabet size, reduced density denominator, colours, and prefix length. -/
def uniformActionBudget (r a Q ℓ k : ℕ) : ℕ :=
  let c := regularRank r
  let U := rankedBudget c 1
  let j := uniformIterations r a Q
  let d := c+j*(c+2*r+2)
  let e := 1+a*(d+a+r+5)
  (k+1)*a*(Q * U^((j+1)*a))*rankedBudget e ℓ*r

set_option maxHeartbeats 1000000 in
theorem primrec_uniformActionBudget :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => uniformActionBudget p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := ℕ × ℕ × ℕ × ℕ × ℕ
  have hr : Primrec (fun p : P => p.1) := Primrec.fst
  have ha : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hQ : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl : Primrec (fun p : P => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec (fun p : P => p.2.2.2.2+1) := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  let c (p : P) := regularRank p.1
  have hc : Primrec c := primrec_regularRank.comp hr
  let U (p : P) := rankedBudget (c p) 1
  have hU : Primrec U := primrec_rankedBudget.comp hc (Primrec.const 1)
  let j (p : P) := uniformIterations p.1 p.2.1 p.2.2.1
  have hj : Primrec j := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp hQ ha)
      (Primrec.succ.comp (Primrec.nat_add.comp ha hr))) hU
  let d (p : P) := c p+j p*(c p+2*p.1+2)
  have hd : Primrec d := Primrec.nat_add.comp hc (Primrec.nat_mul.comp hj
    (Primrec.nat_add.comp (Primrec.nat_add.comp hc (Primrec.nat_mul.comp (Primrec.const 2) hr)) (Primrec.const 2)))
  let e (p : P) := 1+p.2.1*(d p+p.2.1+p.1+5)
  have he : Primrec e := Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp ha
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hd ha) hr) (Primrec.const 5)))
  have hp := primrec_pow.comp hU (Primrec.nat_mul.comp (Primrec.succ.comp hj) ha)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hk ha)
      (Primrec.nat_mul.comp hQ hp)) (primrec_rankedBudget.comp he hl)) hr

set_option maxHeartbeats 2000000 in
/-- Uniform in the cardinalities of the group and alphabet, the reduced
denominator of the target density, colours and prefix length. No dependence
on the action, its number of orbits or the numerator is required. -/
theorem prescribedDensity_uniform_bounded (G A : Type) [Group G] [MulAction G A]
    [Fintype G] [Fintype A] [Nonempty A] :
    ∀ (α : ℚ), 0 < α → α < 1 → ∀ ℓ k : ℕ, 0 < ℓ →
      ∃ N : ℕ, k < N ∧ N ≤ uniformActionBudget (Fintype.card G) (Fintype.card A) α.den ℓ k ∧
        ∀ (χ : Word A N → Fin ℓ) (z : Word A k),
          ∃ v : VariableWord A G N,
            HasPrefix v z ∧ density v = α ∧
            (∀ x y : A, (MulAction.orbitRel G A).r x y →
              χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) ∧
            (∀ g : G, (symbolCount v (.inr g) : ℚ) = α * (N : ℚ) / (Fintype.card G : ℚ)) ∧
            (∀ a : A, (symbolCount v (.inl a) : ℚ) =
              (1-α) * (N : ℚ) / (Fintype.card A : ℚ)) := by
  classical
  obtain ⟨ε,hε,H⟩ := ranked_regular_good G
  let r := Fintype.card G
  let a := Fintype.card A
  let q := Nat.card (Quotient (MulAction.orbitRel G A))
  let c := regularRank r
  let U := rankedBudget c 1
  have hU : ε.den ≤ U := H.bounded.den_le
  have hUpos : 1 ≤ U := ε.den_pos.trans_le hU
  have hqa : q ≤ a := by
    have hh := Nat.card_le_card_of_surjective (Quotient.mk (MulAction.orbitRel G A))
      (fun z => ⟨Quotient.out z,Quotient.out_eq z⟩)
    simpa [q,a,Nat.card_eq_fintype_card] using hh
  intro α hα hα' ℓ k hℓ
  let j := α.den*q*(a+r+1)*U
  let J := uniformIterations r a α.den
  have hj : j ≤ J := by
    unfold j J uniformIterations U c
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqa))
  let D := c+J*(c+2*r+2)
  let E := 1+a*(D+a+r+5)
  let γ := (1-(1-ε)^(j+1))^q
  have h1 := H.forget.density_le_one
  have hI : Insensitive (fun g x : G => g*x) ⊤ ε := H.forget.insensitive hε h1
  obtain ⟨hγ,hgap,hden⟩ := quantitative_orbit_density (A:=A) hI hα' U hU
  change Insensitive (actionFamily G A) (MulAction.orbitRel G A) γ at hγ
  change ((a+r+1 : ℕ) : ℚ)*(1-γ) < 1-α at hgap
  change γ.den ≤ U^((j+1)*q) at hden
  have hgap' : ((Fintype.card A : ℚ) + Fintype.card G + 1)*(1-γ) < 1-α := by
    simpa [a,r,Nat.cast_add] using hgap
  have hγ1 := hγ.2.1
  have hαγ : α < γ := by
    nlinarith [mul_nonneg (show (0:ℚ) ≤ Fintype.card A + Fintype.card G by positivity)
      (sub_nonneg.mpr hγ1)]
  let ρ := α/γ
  obtain ⟨hp,hpq,hfrac⟩ := canonical_positive_fraction (div_pos hα hγ.1)
    ((div_lt_one hγ.1).2 hαγ)
  change 0 < ρ.num.natAbs at hp
  change ρ.num.natAbs < ρ.den at hpq
  change (ρ.num.natAbs : ℚ)/ρ.den = α/γ at hfrac
  have hQ : ρ.den ≤ α.den * U^((J+1)*a) := by
    have hden' : γ.den ≤ U^((J+1)*a) :=
      hden.trans (Nat.pow_le_pow_right hUpos (Nat.mul_le_mul (Nat.add_le_add_right hj 1) hqa))
    dsimp [ρ]
    rw [div_eq_mul_inv]
    apply (rat_den_mul_le _ _).trans
    rw [Rat.den_inv_of_ne_zero hγ.1.ne']
    exact Nat.mul_le_mul_left _ ((numerator_le_den hγ.1 hγ1).trans hden')
  have ht := (H.amplify_iterate hε h1 j).transfer (A:=A)
  have hRank : RankedExpr (actionFamily G A) (MulAction.orbitRel G A) γ E := by
    apply ht.mono
    have hd : c+j*(c+2*r+2) ≤ D := Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) c
    change 1+a*(c+j*(c+2*r+2)+a+2+r+3) ≤ E
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega
  have Ht := hRank.bounded
  obtain ⟨L,hL,hLB,HL⟩ := Ht ℓ 1 ℓ hℓ le_rfl hℓ
  have hw (χ : Word A L → Fin ℓ) : ∃ v : VariableWord A G L, density v = γ ∧
      ∀ x y : A, (MulAction.orbitRel G A).r x y →
        χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y) := by
    obtain ⟨v,hv,hc⟩ := HL.ordinary (fun u => χ (u 0))
    exact ⟨v 0,hv 0,fun x y hxy => hc (fun _ => x) (fun _ => y) (fun _ => hxy)⟩
  obtain ⟨N,hN,hk,hW⟩ := prescribed_at_exact hγ1 hα hαγ hgap' ℓ k ρ.num.natAbs ρ.den L
    hℓ hp hpq hfrac hL hw
  refine ⟨N,hk,?_,hW⟩
  rw [hN]
  exact Nat.mul_le_mul_right r (Nat.mul_le_mul
    (Nat.mul_le_mul_left ((k+1)*a) hQ) hLB)

end Equipartitions
