module

public import Equipartitions.HalesJewett.PrescribedDensity

/-! # Prescribed positive densities of individual constants

Use the uniform theorem at a higher density, repeat its word, and add
a fixed constant word. Positive integer weights encode all strictly
positive rational constant frequencies after clearing denominators.
-/
@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

/-- Prescribe a positive integer weight for each constant and a positive
weight for the variable positions, with equal weights among the formal
group variables. No orbit-invariance of the constant weights is needed.
The witness has length `L * (p + ∑ a, r a)`, and its constant counts
are exactly `L * r a`. -/
theorem prescribedCharacterDensity (G A : Type*) [Group G] [MulAction G A]
    [Fintype G] [Fintype A] [Nonempty A] (p : ℕ) (hp : 0 < p)
    (r : A → ℕ) (hr : ∀ a, 0 < r a) (ℓ k : ℕ) (hℓ : 0 < ℓ) :
    ∃ L : ℕ, k < L ∧
      ∀ (χ : Word A ((p + ∑ a, r a) * L) → Fin ℓ) (z : Word A k),
        ∃ v : VariableWord A G ((p + ∑ a, r a) * L),
          HasPrefix v z ∧ density v = (p : ℚ) / (p + ∑ a, r a : ℕ) ∧
          (∀ x y : A, (MulAction.orbitRel G A).r x y →
            χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) ∧
          (∀ g : G, (symbolCount v (.inr g) : ℚ) =
            (p : ℚ) * L / Fintype.card G) ∧
          (∀ a : A, symbolCount v (.inl a) = r a * L) := by
  classical
  let C := Fintype.card A
  let B := p + C
  let T := p + ∑ a, r a
  let β : ℚ := (p : ℚ) / B
  have hC : 0 < C := Fintype.card_pos
  have hB : 0 < B := by dsimp [B]; omega
  have hβ : 0 < β := div_pos (by positivity) (by positivity)
  have hβ' : β < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast (show p < B by omega))
  obtain ⟨L,hL,H⟩ := prescribedDensity G A β hβ hβ' ℓ k hℓ
  let J := Σ a : A, Fin (r a - 1)
  let m := Fintype.card J
  have hm : C + m = ∑ a, r a := by
    change Fintype.card A + Fintype.card (Σ a : A, Fin (r a - 1)) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hc : Fintype.card A = ∑ _a : A, (1 : ℕ) := by simp
    rw [hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have := hr a
    omega
  have he : B + m = T := by dsimp [B,T]; omega
  have hT : 0 < T := by omega
  have hN : k < T * L := hL.trans_le (by simpa using Nat.mul_le_mul_right L (show 1 ≤ T by omega))
  let I := (Fin B × Fin L) ⊕ (J × Fin L)
  let E : I ≃ Fin (T * L) :=
    (Equiv.sumCongr finProdFinEquiv ((Fintype.equivFin J).prodCongr (Equiv.refl _) |>.trans finProdFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (by change B * L + m * L = T * L; rw [← he]; exact (Nat.add_mul B m L).symm)))
  let : NeZero B := ⟨hB.ne'⟩
  let : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin (T*L)) := ⟨⟨0, by omega⟩⟩
  refine ⟨L,hL,fun χ z => ?_⟩
  let lift (u : Word A L) : I → A := Sum.elim (fun i => u i.2) (fun j => j.1.1)
  obtain ⟨v,hz,hd,hcol,hvar,hconst⟩ := H (fun u => χ (lift u ∘ E.symm)) z
  let w₀ : IndexedVariableWord A G I :=
    Sum.elim (fun i => v i.2) (fun j => Sum.inl j.1.1)
  let w : VariableWord A G (T*L) := w₀ ∘ E.symm
  have hcounts (a : A ⊕ G) :
      symbolCount w a = B * symbolCount v a + L * count (fun j : J => Sum.inl j.1 = a) := by
    change symbolCount (w₀ ∘ E.symm) a = _
    rw [symbolCount_reindex]
    unfold symbolCount w₀
    rw [count.sum]
    change count (fun i : Fin B × Fin L => v i.2 = a) +
      count (fun j : J × Fin L => Sum.inl j.1.1 = a) = _
    rw [count.prod_const (I:=Fin B) (fun i : Fin L => v i = a),
      count.const_prod (J:=Fin L) (fun j : J => Sum.inl j.1 = a), Nat.card_fin, Nat.card_fin]
    ring
  have hone (a : A) : count (fun j : J => Sum.inl j.1 = (Sum.inl a : A ⊕ G)) = r a - 1 := by
    let eqv : {j : J // Sum.inl j.1 = (Sum.inl a : A ⊕ G)} ≃ Fin (r a - 1) :=
      { toFun := fun j => (Sum.inl.inj j.property) ▸ j.val.2
        invFun := fun i => ⟨⟨a,i⟩,rfl⟩
        left_inv := by
          rintro ⟨⟨b,i⟩,h⟩
          have h' : b = a := Sum.inl.inj h
          subst b
          rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr eqv).trans (Nat.card_fin _)
  have hBq : (B : ℚ) ≠ 0 := by positivity
  have hCq : (C : ℚ) ≠ 0 := by positivity
  have hβeq : (B : ℚ) * β = p := by dsimp [β]; field_simp
  have hconst' (a : A) : B * symbolCount v (.inl a) = L := by
    have H' := hconst a
    change (symbolCount v (.inl a) : ℚ) = (1-β)*L/C at H'
    have h : (B : ℚ) * (symbolCount v (.inl a) : ℚ) = L := by
      rw [H']
      field_simp
      have hB' : (B : ℚ) = p + C := by simp [B]
      nlinarith
    exact_mod_cast h
  have hwc (a : A) : symbolCount w (.inl a) = r a * L := by
    rw [hcounts,hconst',hone]
    have h : r a - 1 + 1 = r a := by have := hr a; omega
    calc
      L + L * (r a - 1) = (r a - 1 + 1) * L := by ring
      _ = _ := by rw [h]
  have hwv (g : G) : (symbolCount w (.inr g) : ℚ) = (p : ℚ)*L/Fintype.card G := by
    rw [hcounts]
    simp only [reduceCtorEq, count.false_count, Nat.mul_zero, add_zero, Nat.cast_mul, hvar]
    rw [← mul_div_assoc, ← mul_assoc, hβeq]
  refine ⟨w,?_,?_,?_,hwv,hwc⟩
  · obtain ⟨hkl,hprefix⟩ := hz
    refine ⟨hN.le,fun i => ?_⟩
    have hpos : E (.inl (0,Fin.castLE hkl i)) = Fin.castLE hN.le i := by
      apply Fin.ext
      change (finSumFinEquiv (n:=m*L) (.inl (finProdFinEquiv ((0 : Fin B),Fin.castLE hkl i)))).val = i.val
      rw [finSumFinEquiv_apply_left]
      simp [finProdFinEquiv]
    change w₀ (E.symm (Fin.castLE hN.le i)) = _
    rw [← hpos,E.symm_apply_apply]
    exact hprefix i
  · apply (density_eq_iff _ _).2
    rw [Nat.card_fin, ← sum_variable_counts w, Nat.cast_sum]
    simp only [hwv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  · intro x y hxy
    have He (a : A) : eval (actionFamily G A) w a =
        lift (eval (actionFamily G A) v a) ∘ E.symm := by
      change eval (actionFamily G A) (w₀ ∘ E.symm) a = _
      rw [eval_reindex]
      congr
      funext i
      cases i <;> rfl
    rw [He,He]
    exact hcol x y hxy

private theorem clearPositiveDenominator (q : ℚ) (hq : 0 < q)
    {D : ℕ} (hD : 0 < D) (hdiv : q.den ∣ D) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) = q * D := by
  obtain ⟨b,hb⟩ := hdiv
  have hn := Rat.num_pos.mpr hq
  let n := q.num.natAbs * b
  have hcast : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hn.le
  have he : (n : ℚ) = q * D := by
    rw [hb]
    push_cast [n, ← Rat.mul_den_eq_num]
    rw [show (q.num.natAbs : ℚ) = (q.num : ℚ) by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hcast]
    rw [← Rat.mul_den_eq_num]
    ring
  exact ⟨n,by exact_mod_cast (he ▸ mul_pos hq (show (0:ℚ) < D by positivity)),he⟩

/-- Rational form: every strictly positive constant density is prescribed
independently, and the formal group symbols retain equal frequencies.
Their sum together with the variable density must be one. -/
theorem prescribedRationalCharacterDensity (G A : Type*) [Group G] [MulAction G A]
    [Fintype G] [Fintype A] [Nonempty A] (α : ℚ) (hα : 0 < α)
    (ρ : A → ℚ) (hρ : ∀ a, 0 < ρ a) (hs : α + ∑ a, ρ a = 1)
    (ℓ k : ℕ) (hℓ : 0 < ℓ) :
    ∃ N : ℕ, k < N ∧
      ∀ (χ : Word A N → Fin ℓ) (z : Word A k),
        ∃ v : VariableWord A G N,
          HasPrefix v z ∧ density v = α ∧
          (∀ x y : A, (MulAction.orbitRel G A).r x y →
            χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) ∧
          (∀ g : G, (symbolCount v (.inr g) : ℚ) =
            α * N / Fintype.card G) ∧
          (∀ a : A, (symbolCount v (.inl a) : ℚ) = ρ a * N) := by
  classical
  let D := α.den * ∏ a, (ρ a).den
  have hD : 0 < D := Nat.mul_pos α.den_pos (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun a _ => (ρ a).den_pos.ne')))
  obtain ⟨p,hp,hpc⟩ := clearPositiveDenominator α hα hD (dvd_mul_right _ _)
  have hdiv (a : A) : (ρ a).den ∣ D :=
    (Finset.dvd_prod_of_mem (fun a => (ρ a).den) (Finset.mem_univ a)).trans (dvd_mul_left _ _)
  choose r hr hrc using fun a => clearPositiveDenominator (ρ a) (hρ a) hD (hdiv a)
  have he : p + ∑ a, r a = D := by
    have H : ((p + ∑ a, r a : ℕ) : ℚ) = D := by
      push_cast
      rw [hpc]
      simp_rw [hrc]
      rw [← Finset.sum_mul, ← add_mul, hs, one_mul]
    exact_mod_cast H
  let T := p + ∑ a, r a
  obtain ⟨L,hL,H⟩ := prescribedCharacterDensity G A p hp r hr ℓ k hℓ
  have hN : k < T * L := hL.trans_le (by
    have ht : 1 ≤ T := by dsimp [T]; omega
    simpa using Nat.mul_le_mul_right L ht)
  refine ⟨T*L,hN,fun χ z => ?_⟩
  obtain ⟨v,hz,hd,hcol,hvar,hconst⟩ := H χ z
  have hT : (T : ℚ) = D := by exact_mod_cast he
  have hTL : ((T*L : ℕ) : ℚ) = (D : ℚ)*L := by
    calc
      _ = (T : ℚ)*L := Nat.cast_mul _ _
      _ = _ := by rw [hT]
  refine ⟨v,hz,?_,hcol,?_,?_⟩
  · rw [hd]
    change (p : ℚ) / T = α
    rw [hpc,hT]
    field_simp
  · intro g
    rw [hvar,hpc]
    rw [hTL]
    ring
  · intro a
    rw [hconst,Nat.cast_mul,hrc]
    change ρ a * (D : ℚ)*L = ρ a * ((T*L : ℕ) : ℚ)
    rw [hTL]
    ring

end Equipartitions
