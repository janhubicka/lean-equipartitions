module

public import Equipartitions.HalesJewett.Positive
public import Equipartitions.HalesJewett.Amplification
public import Equipartitions.Words.Frequencies

/-! # Hales–Jewett with prescribed variable density

The final theorem proves the complete contract from `Statements.lean`,
including an arbitrary constant prefix and both frequency requirements.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

private theorem positive_fraction {r : ℚ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ (p : ℚ)/q = r := by
  let p := r.num.natAbs
  let q := r.den
  have hn : 0 < r.num := Rat.num_pos.mpr h0
  have hp : 0 < p := Int.natAbs_pos.mpr (ne_of_gt hn)
  have hq : 0 < q := r.den_pos
  have he : (p : ℚ)/q = r := by
    have hh : (p : ℤ) = r.num := Int.natAbs_of_nonneg hn.le
    rw [show (p : ℚ) = (r.num : ℚ) by exact_mod_cast hh]
    exact Rat.num_div_den r
  have hpq : (p : ℚ) < q := (div_lt_one (by positivity)).1 (he.trans_lt h1)
  exact ⟨p,q,hp,by exact_mod_cast hpq,he⟩

/-- Symmetrization and padding. Any insensitive density strictly above `α`
yields the full conclusion at exactly `α`, including the prefix and counts. -/
theorem prescribed_at {G A : Type*} [Group G] [MulAction G A] [Fintype G] [Fintype A] [Nonempty A]
    {α γ : ℚ} (hγ : Insensitive (actionFamily G A) (MulAction.orbitRel G A) γ)
    (hα : 0 < α) (hαγ : α < γ) (ℓ k : ℕ) (hℓ : 0 < ℓ) :
    ∃ N : ℕ, k < N ∧
      ∀ (χ : Word A N → Fin ℓ) (z : Word A k),
        ∃ v : VariableWord A G N,
          HasPrefix v z ∧ density v = α ∧
          (∀ x y : A, (MulAction.orbitRel G A).r x y →
            χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) ∧
          (∀ g : G, (symbolCount v (.inr g) : ℚ) = α * (N : ℚ) / (Fintype.card G : ℚ)) ∧
          (MulAction.IsPretransitive G A → ∀ a : A, (symbolCount v (.inl a) : ℚ) =
            (1-α) * (N : ℚ) / (Fintype.card A : ℚ)) := by
  classical
  have hγpos : 0 < γ := hα.trans hαγ
  obtain ⟨P,Q,hP,hPQ,hfrac⟩ := positive_fraction (div_pos hα hγpos)
    ((div_lt_one hγpos).2 hαγ)
  have hQ : 0 < Q := hP.trans hPQ
  obtain ⟨L,hL,hwitness⟩ := hγ.oneWord.2.2 ℓ hℓ
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let D := L * Fintype.card G
  let M := (k+1) * Fintype.card A
  let b := (k+1) * (Q-P) * D
  let m := b * Fintype.card A
  let t := M * P
  let N := m + t*D
  have hD : 0 < D := Nat.mul_pos hL Fintype.card_pos
  have hsub : 0 < Q-P := Nat.sub_pos_of_lt hPQ
  have hM : 0 < M := by dsimp [M]; positivity
  have ht : 0 < t := Nat.mul_pos hM hP
  have hb : k < b := by
    have h1 : k+1 ≤ (k+1)*(Q-P) := by simpa using Nat.mul_le_mul_left (k+1) hsub
    have h2 : (k+1)*(Q-P) ≤ b := by
      dsimp [b]
      simpa using Nat.mul_le_mul_left ((k+1)*(Q-P)) hD
    omega
  have hm : k < m := hb.trans_le (by
    dsimp [m]
    have h : 1 ≤ Fintype.card A := Fintype.card_pos
    simpa using Nat.mul_le_mul_left b h)
  have hN : k < N := hm.trans_le (Nat.le_add_right _ _)
  let : Nonempty (Fin N) := ⟨⟨0, Nat.zero_lt_of_lt hN⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, Nat.zero_lt_of_lt hm⟩⟩
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let I := Fin m ⊕ (Fin t × (Fin L × G))
  let et : Fin t × (Fin L × G) ≃ Fin (t*D) :=
    (Fintype.equivFin _).trans (finCongr (by simp [D]))
  let E : I ≃ Fin N := (Equiv.sumCongr (Equiv.refl _) et).trans finSumFinEquiv
  refine ⟨N,hN,fun χ z => ?_⟩
  obtain ⟨hkm,z',hz',hbal⟩ := exists_balanced_prefix hb.le z
  let χ' (u : Word A L) : Fin ℓ := χ ((Sum.elim z' (fun ij => symmetrizeEval u ij.2)) ∘ E.symm)
  obtain ⟨v,hdv,hcv⟩ := hwitness χ'
  let w₀ : IndexedVariableWord A G I := Sum.elim (Sum.inl ∘ z') (fun ij => symmetrize v ij.2)
  let w : VariableWord A G N := w₀ ∘ E.symm
  have hdSymm : density (symmetrize v) = γ := (density_symmetrize v).trans hdv
  have hmass : (variableCount (symmetrize v) : ℚ) = γ * (D : ℚ) := by
    have h := (density_eq_iff _ _).1 hdSymm
    simpa [D, Nat.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul] using h
  have hvcount : variableCount w = t * variableCount (symmetrize v) := by
    change variableCount (w₀ ∘ E.symm) = _
    rw [variableCount_reindex]
    unfold variableCount w₀
    rw [count.sum]
    change count (fun i : Fin m => isVariable (Sum.inl (z' i) : A ⊕ G)) +
      count (fun ij : Fin t × (Fin L × G) => isVariable (symmetrize v ij.2)) = _
    rw [count.prod_const (fun j => isVariable (symmetrize v j))]
    simp [isVariable]
  have hcross : (P : ℚ)*γ = α*(Q : ℚ) := (div_eq_div_iff (by positivity) hγpos.ne').1 hfrac
  have hNreal : (N : ℚ) = (M : ℚ) * Q * D := by
    dsimp [N,m,b,t,M]
    push_cast [Nat.cast_sub hPQ.le]
    ring
  have htreal : (t : ℚ) = (M : ℚ) * P := by simp [t]
  have hd : density w = α := by
    apply (density_eq_iff _ _).2
    rw [hvcount, Nat.cast_mul, hmass, Nat.card_fin, hNreal, htreal]
    calc
      (M : ℚ) * P * (γ * D) = M * ((P : ℚ)*γ) * D := by ring
      _ = α * (M * Q * D) := by rw [hcross]; ring
  have hcount (a : A ⊕ G) : symbolCount w a =
      count (fun i : Fin m => Sum.inl (z' i) = a) + t * symbolCount (symmetrize v) a := by
    change symbolCount (w₀ ∘ E.symm) a = _
    rw [symbolCount_reindex]
    unfold symbolCount w₀
    rw [count.sum]
    change count (fun i : Fin m => Sum.inl (z' i) = a) +
      count (fun ij : Fin t × (Fin L × G) => symmetrize v ij.2 = a) = _
    rw [count.prod_const (fun j => symmetrize v j = a), Nat.card_fin]
  refine ⟨w,?_, hd, ?_, ?_, ?_⟩
  · refine ⟨hN.le, fun i => ?_⟩
    have hei : E (.inl (Fin.castLE hkm i)) = Fin.castLE hN.le i := by
      change finSumFinEquiv (.inl (Fin.castLE hkm i)) = _
      rw [finSumFinEquiv_apply_left]
      exact Fin.ext rfl
    change w₀ (E.symm (Fin.castLE hN.le i)) = Sum.inl (z i)
    rw [← hei, E.symm_apply_apply]
    exact congrArg Sum.inl (hz' i)
  · intro x y hxy
    have he (x : A) : eval (actionFamily G A) w x =
        (Sum.elim z' (fun ij => symmetrizeEval (eval (actionFamily G A) v x) ij.2)) ∘ E.symm := by
      change eval (actionFamily G A) (w₀ ∘ E.symm) x = _
      rw [eval_reindex]
      congr 1
      funext pos
      cases pos with
      | inl i => rfl
      | inr j => exact congrFun (eval_symmetrize v x) j.2
    rw [he, he]
    exact hcv x y hxy
  · intro g
    have hu (g h : G) : symbolCount w (.inr g) = symbolCount w (.inr h) := by
      rw [hcount,hcount]
      simp only [reduceCtorEq, count.false_count, zero_add]
      rw [symmetrize_variables v g h]
    simpa only [hd, Nat.card_fin] using variable_frequency w hu g
  · intro htrans a
    let := htrans
    have hu (a b' : A) : symbolCount w (.inl a) = symbolCount w (.inl b') := by
      rw [hcount,hcount]
      simp only [Sum.inl.injEq]
      change content z' a + t * symbolCount (symmetrize v) (.inl a) =
        content z' b' + t * symbolCount (symmetrize v) (.inl b')
      rw [hbal a,hbal b',symmetrize_constants v a b']
    simpa only [hd,Nat.card_fin] using constant_frequency w hu a

/-- Hales–Jewett with prescribed variable density (Theorem 1 of
`equipartitions.tex`). This is the complete, unconditional statement. -/
theorem prescribedDensity (G A : Type*) [Group G] [MulAction G A]
    [Fintype G] [Fintype A] [Nonempty A] : PrescribedDensity G A := by
  intro α hα hα' ℓ k hℓ
  obtain ⟨ε,hε⟩ := regular_good G
  obtain ⟨γ,hαγ,hγ⟩ := hε.orbit_density_gt (A:=A) hα'
  exact prescribed_at hγ hα hαγ ℓ k hℓ

end Equipartitions
