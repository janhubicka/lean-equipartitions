/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.HalesJewett.Amplification
public import Equipartitions.HalesJewett.Positive
public import Equipartitions.Words.Frequencies

/-! # Hales–Jewett with prescribed variable density

The constant frequencies are uniform even for intransitive actions. Rather than
track orbits in iterated composition, recover constant counts from an evaluation
after symmetrization, modulo the number of original variable positions.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

/-- Prescribe all multiplicities at once, reserving room for any given prefix. -/
theorem exists_prefix_counts {A : Type*} [Fintype A] {k m : ℕ}
    (z : Word A k) (r : A → ℕ) (hk : ∀ a, k ≤ r a)
    (hs : ∑ a, r a = m) (hkm : k ≤ m) :
    ∃ u : Word A m, (∀ i, u (Fin.castLE hkm i) = z i) ∧ content u = r := by
  classical
  let e : Fin m ≃ (Σ a, Fin (r a)) :=
    ((Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sigma, hs]))).symm
  let f (i : Fin k) := e (Fin.castLE hkm i)
  let g (i : Fin k) : Σ a, Fin (r a) := ⟨z i, Fin.castLE (hk _) i⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin m => x.val) (e.injective h))
  have hg : Function.Injective g := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Σ a, Fin (r a) => x.2.val) h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨Sigma.fst ∘ (e.trans σ), fun i => congrArg Sigma.fst (hσ i), ?_⟩
  rw [content_reindex]
  funext a
  let q : {x : Σ a, Fin (r a) // x.1 = a} ≃ Fin (r a) :=
    { toFun := fun x => x.property ▸ x.val.2
      invFun := fun i => ⟨⟨a,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨b,i⟩,h⟩; change b = a at h; subst b; rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr q).trans (Nat.card_fin _)

/-- Each variable contributes the same multiplicity after symmetrization. -/
theorem translated_content {G A : Type*} [Group G] [MulAction G A] [Fintype G]
    {L : ℕ} (v : VariableWord A G L) (x a : A) :
    content (symmetrizeEval (G:=G) (eval (actionFamily G A) v x)) a =
      symbolCount (symmetrize v) (.inl a) + variableCount v * count (fun g : G => g • x = a) := by
  classical
  unfold content symbolCount variableCount
  rw [count.prod, count.prod, count_eq_sum (fun i => isVariable (v i)),
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : v i with
  | inl c => simp [symmetrizeEval, eval, symmetrize, actSymbol, h]
  | inr g =>
    simp [symmetrizeEval, eval, symmetrize, actSymbol, h, actionFamily, ← mul_smul]
    exact count.congr (Equiv.mulRight g) (fun _ => Iff.rfl)

/-- The extra constant positions can cover every deficit independently of
the input coloring. A full copy of the alphabet is reserved for each unit
of slack. -/
theorem fill_counts {A : Type*} [Fintype A] {k b t : ℕ}
    (z : Word A k) (s : A → ℕ) (p : ℕ) (ht : t = Fintype.card A * p)
    (room : k + t * (∑ a, s a) ≤ b) (hkm : k ≤ b * Fintype.card A) :
    ∃ u : Word A (b * Fintype.card A), (∀ i, u (Fin.castLE hkm i) = z i) ∧
      ∀ a a', content u a + t * s a = content u a' + t * s a' := by
  classical
  let B := b + p * ∑ a, s a
  let r (a : A) := B - t * s a
  have he (a : A) : k + t * s a ≤ B := by
    have hh : s a ≤ ∑ j, s j := Finset.single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left t hh) k).trans
      (room.trans (Nat.le_add_right _ _))
  have hr (a : A) : r a + t * s a = B := Nat.sub_add_cancel (by have := he a; omega)
  have hs : ∑ a, r a = b * Fintype.card A := by
    apply Nat.add_right_cancel (m := t * ∑ a, s a)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [hr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, ht]
    unfold B
    ring
  obtain ⟨u,hu,hc⟩ := exists_prefix_counts z r (fun a => by have := he a; have := hr a; omega) hs hkm
  exact ⟨u,hu,fun a a' => by rw [hc, hr, hr]⟩

private theorem slack {α γ : ℚ} {P Q L d g V C : ℕ}
    (hL : 0 < L) (hg : 0 < g) (hp : 0 < P) (hpq : P < Q)
    (hcross : (P : ℚ) * γ = α * Q)
    (hv : (V : ℚ) = γ * L) (hc : (C : ℚ) = (1-γ) * (L*g : ℚ))
    (hγ : γ ≤ 1) (hα : 0 < α)
    (hgap : ((d : ℚ) + g + 1)*(1-γ) < 1-α) :
    C < V ∧ d * P * C < (Q-P)*(L*g) := by
  have hn : 0 ≤ 1-γ := by linarith
  have h₁ : (g : ℚ)*(1-γ) < γ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) hn]
  have h₂ : (d : ℚ)*(1-γ) < γ-α := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) g) hn]
  constructor
  · have hh : (C : ℚ) < V := by
      rw [hc,hv]
      linarith [mul_lt_mul_of_pos_right h₁ (show (0:ℚ) < L by positivity)]
    exact_mod_cast hh
  · have hq : (P:ℚ) < Q := by exact_mod_cast hpq
    have hh : (d:ℚ)*P*(1-γ) < Q-P := by
      have ha := mul_lt_mul_of_pos_left (show α < 1 by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) hn]) (sub_pos.mpr hq)
      linarith [mul_lt_mul_of_pos_left h₂ (show (0:ℚ) < P by positivity),
        mul_le_mul_of_nonneg_right hq.le hn]
    have h : (d:ℚ)*P*C < ((Q-P : ℕ) : ℚ)*(L*g) := by
      rw [hc, Nat.cast_sub hpq.le]
      linarith [mul_lt_mul_of_pos_right hh (show (0:ℚ) < L*g by positivity)]
    exact_mod_cast h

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

/-- Exact witness length for the padding step, given an insensitive word length
and a fraction P/Q representing α/γ. -/
theorem prescribed_at_exact {G A : Type*} [Group G] [MulAction G A] [Fintype G] [Fintype A] [Nonempty A]
    {α γ : ℚ} (hγ : γ ≤ 1)
    (hα : 0 < α) (hαγ : α < γ)
    (hgap : ((Fintype.card A : ℚ) + Fintype.card G + 1)*(1-γ) < 1-α)
    (ℓ k P Q L : ℕ) (hℓ : 0 < ℓ) (hP : 0 < P) (hPQ : P < Q)
    (hfrac : (P : ℚ)/Q = α/γ) (hL : 0 < L)
    (hwitness : ∀ χ : Word A L → Fin ℓ, ∃ v : VariableWord A G L,
      density v = γ ∧ ∀ x y : A, (MulAction.orbitRel G A).r x y →
        χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) :
    ∃ N : ℕ, N = (k+1) * Fintype.card A * Q * L * Fintype.card G ∧ k < N ∧
      ∀ (χ : Word A N → Fin ℓ) (z : Word A k),
        ∃ v : VariableWord A G N,
          HasPrefix v z ∧ density v = α ∧
          (∀ x y : A, (MulAction.orbitRel G A).r x y →
            χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) ∧
          (∀ g : G, (symbolCount v (.inr g) : ℚ) = α * (N : ℚ) / (Fintype.card G : ℚ)) ∧
          (∀ a : A, (symbolCount v (.inl a) : ℚ) =
            (1-α) * (N : ℚ) / (Fintype.card A : ℚ)) := by
  classical
  have hγpos : 0 < γ := hα.trans hαγ
  have hQ : 0 < Q := hP.trans hPQ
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
  have hNexact : N = (k+1) * Fintype.card A * Q * L * Fintype.card G := by
    calc
      N = (k+1) * Fintype.card A * (Q-P+P) * (L * Fintype.card G) := by
        dsimp [N,m,b,t,D,M]
        ring
      _ = _ := by rw [Nat.sub_add_cancel hPQ.le]; ring
  refine ⟨N,hNexact,hN,fun χ z => ?_⟩
  -- The number of variable sites is fixed before we see the coloring.
  obtain ⟨v₀,hd₀,_⟩ := hwitness (fun _ => ⟨0,hℓ⟩)
  let V := variableCount v₀
  let pad (c : A → ℕ) : Word A m :=
    if h : ∃ u : Word A m, (∀ i, u (Fin.castLE hm.le i) = z i) ∧
        ∀ a a', content u a + t * c a = content u a' + t * c a'
    then h.choose else fun _ => Classical.arbitrary A
  -- The remainder is independent of the evaluation input, so it selects
  -- a single prefix for every point without knowing the witness in advance.
  let decode (u : Word A L) (a : A) := content (symmetrizeEval (G:=G) u) a % V
  let χ' (u : Word A L) : Fin ℓ :=
    χ ((Sum.elim (pad (decode u)) (fun ij => symmetrizeEval u ij.2)) ∘ E.symm)
  obtain ⟨v,hdv,hcv⟩ := hwitness χ'
  let c (a : A) := symbolCount (symmetrize v) (.inl a)
  let z' := pad c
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
  have hv : (V : ℚ) = γ * L := by
    simpa only [V, Nat.card_fin] using (density_eq_iff _ _).1 hd₀
  have heq : variableCount v = V := by
    have hh : (variableCount v : ℚ) = V := by
      rw [hv]
      simpa only [Nat.card_fin] using (density_eq_iff _ _).1 hdv
    exact_mod_cast hh
  have hc : ((∑ a, c a : ℕ) : ℚ) = (1-γ) * (L * (Fintype.card G : ℚ)) := by
    have sum : (∑ a, c a) + variableCount (symmetrize v) = D := by
      simpa [c,D,Nat.card_prod,Nat.card_eq_fintype_card] using sum_constant_counts (symmetrize v)
    have sum' : ((∑ a, c a : ℕ) : ℚ) + variableCount (symmetrize v) = D := by exact_mod_cast sum
    rw [hmass] at sum'
    simp only [D, Nat.cast_mul] at sum'
    linarith
  obtain ⟨hsmall,hspace⟩ := slack hL Fintype.card_pos hP hPQ hcross hv hc hγ hα hgap
  have hdecode (x : A) : decode (eval (actionFamily G A) v x) = c := by
    funext a
    unfold decode
    rw [translated_content, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hsmall
  have room : k + t * (∑ a, c a) ≤ b := by
    have h := Nat.mul_le_mul_left (k+1) hspace
    rw [Nat.succ_eq_add_one, Nat.mul_add, mul_one] at h
    simp only [t,M,b,D,mul_assoc] at h ⊢
    omega
  have hpad := fill_counts z c ((k+1)*P) (show t = Fintype.card A * ((k+1)*P) by
    dsimp [t,M]; ring) room hm.le
  have hpadded : (∀ i, z' (Fin.castLE hm.le i) = z i) ∧
      ∀ a a', content z' a + t * c a = content z' a' + t * c a' := by
    unfold z' pad
    rw [dite_eq_left hpad]
    exact hpad.choose_spec
  obtain ⟨hz',hbal⟩ := hpadded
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
    have hei : E (.inl (Fin.castLE hm.le i)) = Fin.castLE hN.le i := by
      change finSumFinEquiv (.inl (Fin.castLE hm.le i)) = _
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
    have eq := hcv x y hxy
    unfold χ' at eq
    rw [hdecode, hdecode] at eq
    exact eq
  · intro g
    have hu (g h : G) : symbolCount w (.inr g) = symbolCount w (.inr h) := by
      rw [hcount,hcount]
      simp only [reduceCtorEq, count.false_count, zero_add]
      rw [symmetrize_variables v g h]
    simpa only [hd, Nat.card_fin] using variable_frequency w hu g
  · intro a
    have hu (a b' : A) : symbolCount w (.inl a) = symbolCount w (.inl b') := by
      rw [hcount,hcount]
      simp only [Sum.inl.injEq]
      change content z' a + t * symbolCount (symmetrize v) (.inl a) =
        content z' b' + t * symbolCount (symmetrize v) (.inl b')
      exact hbal a b'
    simpa only [hd,Nat.card_fin] using constant_frequency w hu a

/-- Symmetrization and padding at a prescribed density. -/
theorem prescribed_at {G A : Type*} [Group G] [MulAction G A] [Fintype G] [Fintype A] [Nonempty A]
    {α γ : ℚ} (hγ : Insensitive (actionFamily G A) (MulAction.orbitRel G A) γ)
    (hα : 0 < α) (hαγ : α < γ)
    (hgap : ((Fintype.card A : ℚ) + Fintype.card G + 1)*(1-γ) < 1-α)
    (ℓ k : ℕ) (hℓ : 0 < ℓ) :
    ∃ N : ℕ, k < N ∧
      ∀ (χ : Word A N → Fin ℓ) (z : Word A k),
        ∃ v : VariableWord A G N,
          HasPrefix v z ∧ density v = α ∧
          (∀ x y : A, (MulAction.orbitRel G A).r x y →
            χ (eval (actionFamily G A) v x) = χ (eval (actionFamily G A) v y)) ∧
          (∀ g : G, (symbolCount v (.inr g) : ℚ) = α * (N : ℚ) / (Fintype.card G : ℚ)) ∧
          (∀ a : A, (symbolCount v (.inl a) : ℚ) =
            (1-α) * (N : ℚ) / (Fintype.card A : ℚ)) := by
  have hγpos : 0 < γ := hα.trans hαγ
  obtain ⟨P,Q,hP,hPQ,hfrac⟩ := positive_fraction (div_pos hα hγpos)
    ((div_lt_one hγpos).2 hαγ)
  obtain ⟨L,hL,hwitness⟩ := hγ.oneWord.2.2 ℓ hℓ
  obtain ⟨N,_,hN,H⟩ := prescribed_at_exact hγ.2.1 hα hαγ hgap ℓ k P Q L hℓ hP hPQ hfrac hL hwitness
  exact ⟨N,hN,H⟩

/-- Hales–Jewett with prescribed variable density (Theorem 1 of
`equipartitions.tex`). This is the complete, unconditional statement. -/
theorem prescribedDensity (G A : Type*) [Group G] [MulAction G A]
    [Fintype G] [Fintype A] [Nonempty A] : PrescribedDensity G A := by
  intro α hα hα' ℓ k hℓ
  obtain ⟨ε,hε⟩ := regular_good G
  let d : ℚ := Fintype.card A + (Fintype.card G : ℚ) + 1
  have hd : 0 < d := by unfold d; positivity
  have ht : max α (1 - (1-α)/d) < 1 :=
    max_lt hα' (sub_lt_self _ (div_pos (sub_pos.mpr hα') hd))
  obtain ⟨γ,hg,hγ⟩ := hε.orbit_density_gt (A:=A) ht
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hg
  have gap := (lt_div_iff₀ hd).mp (show 1-γ < (1-α)/d by linarith)
  rw [mul_comm] at gap
  exact prescribed_at hγ hα ha gap ℓ k hℓ

/-- Prescribed-density Hales–Jewett for an arbitrary nonempty finite color
type, avoiding a conversion to a numbered palette in client proofs. -/
theorem prescribedDensity_finite_colors (G A C : Type*) [Group G] [MulAction G A]
    [Fintype G] [Fintype A] [Nonempty A] [Finite C] [Nonempty C]
    (α : ℚ) (ha : 0 < α) (hb : α < 1) (k : ℕ) :
    ∃ N : ℕ, k < N ∧
      ∀ (χ : Word A N → C) (z : Word A k),
        ∃ v : VariableWord A G N,
          VariableWord.HasPrefix v z ∧ VariableWord.density v = α ∧
          (∀ x y : A, (MulAction.orbitRel G A).r x y →
            χ (VariableWord.eval (actionFamily G A) v x) =
              χ (VariableWord.eval (actionFamily G A) v y)) ∧
          (∀ g : G, (VariableWord.symbolCount v (.inr g) : ℚ) =
            α * (N : ℚ) / (Fintype.card G : ℚ)) ∧
          (∀ a : A, (VariableWord.symbolCount v (.inl a) : ℚ) =
            (1 - α) * (N : ℚ) / (Fintype.card A : ℚ)) := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let e := Fintype.equivFin C
  obtain ⟨N, hN, H⟩ := prescribedDensity G A α ha hb (Fintype.card C) k Fintype.card_pos
  refine ⟨N, hN, fun χ z => ?_⟩
  obtain ⟨v, hp, hd, hc, hg, ha'⟩ := H (e ∘ χ) z
  exact ⟨v, hp, hd, fun x y h => e.injective (hc x y h), hg, ha'⟩

end Equipartitions
