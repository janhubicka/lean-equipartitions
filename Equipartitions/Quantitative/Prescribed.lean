module

public import Equipartitions.Quantitative.Transfer

/-! # Primitive-recursive bounds with fixed finite action

This ties the numerical majorant to the complete prescribed-density
conclusion, including arbitrary prefixes and both frequency equalities.
The group and action are fixed; uniformity in their cardinalities is
not asserted.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- The denominator of the target density, the number of colours, and
the length of the prescribed prefix are the three varying inputs. -/
def fixedActionBudget (B : ℕ → ℕ) (r a q U Q ℓ k : ℕ) : ℕ :=
  let j := Q*q*(a+r+1)*U
  (k+1)*a*(Q * U^((j+1)*q)) * orbitBudget B r a q j ℓ * r

set_option maxHeartbeats 1000000 in
theorem primrec_fixedActionBudget {B : ℕ → ℕ} (hB : Primrec B) (r a q U : ℕ) :
    Primrec (fun p : ℕ × ℕ × ℕ => fixedActionBudget B r a q U p.1 p.2.1 p.2.2) := by
  let j (p : ℕ × ℕ × ℕ) := p.1*q*(a+r+1)*U
  have hj : Primrec j := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.const q))
      (Primrec.const (a+r+1))) (Primrec.const U)
  have hk : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hpow : Primrec (fun p : ℕ × ℕ × ℕ => U^((j p+1)*q)) :=
    primrec_pow.comp (Primrec.const U)
      (Primrec.nat_mul.comp (Primrec.succ.comp hj) (Primrec.const q))
  have ho : Primrec (fun p : ℕ × ℕ × ℕ => orbitBudget B r a q (j p) p.2.1) :=
    (primrec_orbitBudget hB r a q).comp hj (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hk (Primrec.const a))
        (Primrec.nat_mul.comp Primrec.fst hpow)) ho) (Primrec.const r)

private theorem canonical_positive_fraction {ρ : ℚ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < ρ.num.natAbs ∧ ρ.num.natAbs < ρ.den ∧
      (ρ.num.natAbs : ℚ)/ρ.den = ρ := by
  have hn := Rat.num_pos.mpr h0
  have hp := Int.natAbs_pos.mpr (ne_of_gt hn)
  have he : (ρ.num.natAbs : ℚ)/ρ.den = ρ := by
    have hh : (ρ.num.natAbs : ℤ) = ρ.num := Int.natAbs_of_nonneg hn.le
    rw [show (ρ.num.natAbs : ℚ) = (ρ.num : ℚ) by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hh]
    exact Rat.num_div_den ρ
  have hpq : (ρ.num.natAbs : ℚ) < ρ.den :=
    (div_lt_one (by positivity)).1 (he.trans_lt h1)
  exact ⟨hp,by exact_mod_cast hpq,he⟩

private theorem numerator_le_den {γ : ℚ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    γ.num.natAbs ≤ γ.den := by
  have hh : (γ.num.natAbs : ℤ) = γ.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr h0).le
  have he : (γ.num.natAbs : ℚ)/γ.den = γ := by
    rw [show (γ.num.natAbs : ℚ) = (γ.num : ℚ) by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hh]
    exact Rat.num_div_den γ
  have h : (γ.num.natAbs : ℚ) ≤ γ.den := (div_le_one (by positivity)).1 (he.trans_le h1)
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
/-- A genuine primitive-recursive length bound for the full prescribed-density
theorem for each fixed finite action. It is uniform in the rational density
denominator, number of colours, and prefix length, but not in the action. -/
theorem prescribedDensity_fixedAction_primrec (G A : Type) [Group G] [MulAction G A]
    [Fintype G] [Fintype A] [Nonempty A] :
    ∃ B : ℕ × ℕ × ℕ → ℕ, Primrec B ∧
      ∀ (α : ℚ), 0 < α → α < 1 → ∀ ℓ k : ℕ, 0 < ℓ →
      ∃ N : ℕ, k < N ∧ N ≤ B (α.den,ℓ,k) ∧
        ∀ (χ : Word A N → Fin ℓ) (z : Word A k),
          ∃ v : VariableWord A G N,
            HasPrefix v z ∧ density v = α ∧
            (∀ x y : A, (MulAction.orbitRel G A).r x y →
              χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) ∧
            (∀ g : G, (symbolCount v (.inr g) : ℚ) = α * (N : ℚ) / (Fintype.card G : ℚ)) ∧
            (∀ a : A, (symbolCount v (.inl a) : ℚ) =
              (1-α) * (N : ℚ) / (Fintype.card A : ℚ)) := by
  classical
  obtain ⟨ε,hε,H⟩ := quantitative_regular_good G
  obtain ⟨B,hB,HB⟩ := H.primrec_bound
  let r := Fintype.card G
  let a := Fintype.card A
  let q := Nat.card (Quotient (MulAction.orbitRel G A))
  let U := ε.den
  refine ⟨fun p => fixedActionBudget B r a q U p.1 p.2.1 p.2.2,
    primrec_fixedActionBudget hB r a q U, fun α hα hα' ℓ k hℓ => ?_⟩
  let j := α.den*q*(a+r+1)*U
  let γ := (1-(1-ε)^(j+1))^q
  have hI : Insensitive (fun g x : G => g*x) ⊤ ε := H.insensitive hε H.density_le_one
  obtain ⟨hγ,hgap,hden⟩ := quantitative_orbit_density (A:=A) hI hα' U le_rfl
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
  have hQ : ρ.den ≤ α.den * U^((j+1)*q) := by
    dsimp [ρ]
    rw [div_eq_mul_inv]
    apply (rat_den_mul_le _ _).trans
    rw [Rat.den_inv_of_ne_zero hγ.1.ne']
    exact Nat.mul_le_mul_left _ ((numerator_le_den hγ.1 hγ1).trans hden)
  have ht := (HB.amplify_iterate hε H.density_le_one j).transfer (A:=A)
  have Ht : TaggedBound (actionFamily G A) (MulAction.orbitRel G A) γ
      (orbitBudget B r a q j) := ht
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
