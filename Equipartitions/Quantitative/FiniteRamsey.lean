module

public import Equipartitions.Quantitative.ArithmeticLayers

/-! # Elementary-step finite Ramsey bounds

The arity reduction is the usual end-homogeneous sequence argument.
At each selection, one vector colour records all subsets of the selected
prefix. This avoids induction on the palette.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions

open Finset

/-- A cardinality form of pigeonhole, with a large homogeneous subset. -/
theorem finite_pigeonhole {C : Type} [Fintype C] (f : ℕ → C)
    (T : Finset ℕ) {p q : ℕ} (hp : Fintype.card C ≤ p) (_hq : 0 < q)
    (hT : p*q ≤ T.card) (hne : 0 < Fintype.card C) :
    ∃ U ⊆ T, q ≤ U.card ∧ ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  classical
  let S (c : C) := T.filter (fun i => f i = c)
  have ex : ∃ c, q ≤ (S c).card := by
    by_contra! h
    have low : (∑ c, (S c).card) < ∑ _c : C, q := by
      apply Finset.sum_lt_sum
      · intro c _; exact (h c).le
      · have : Nonempty C := Fintype.card_pos_iff.mp hne
        exact ⟨Classical.arbitrary C,Finset.mem_univ _,h _⟩
    have hsum := Finset.sum_fiberwise T f (fun _ => (1:ℕ))
    simp [S] at hsum low
    have hh := Nat.mul_le_mul_right q hp
    omega
  obtain ⟨c,hc⟩ := ex
  exact ⟨S c,Finset.filter_subset _ _,hc,fun x hx y hy =>
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩

private def Ordered (P T : Finset ℕ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ T, a < b

private def EndStable {C : Type} (χ : Finset ℕ → C) (P T : Finset ℕ) : Prop :=
  ∀ s ⊆ P, s.Nonempty → ∀ x ∈ P ∪ T, (∀ a ∈ s, a < x) →
    ∀ y ∈ P ∪ T, (∀ a ∈ s, a < y) → χ (insert x s) = χ (insert y s)

/-- Select one vertex and thin the remaining set simultaneously for all
subsets of the new prefix. -/
private theorem end_step {C : Type} [Fintype C] [Nonempty C] (χ : Finset ℕ → C)
    (P T : Finset ℕ) (M p q : ℕ) (hp : Fintype.card C^(2^M) ≤ p)
    (hq : 0 < q) (hP : P.card < M) (hT : (p+1)*q ≤ T.card)
    (ord : Ordered P T) (stab : EndStable χ P T) :
    ∃ P' T', P ⊆ P' ∧ P'.card = P.card+1 ∧ P' ∪ T' ⊆ P ∪ T ∧
      q ≤ T'.card ∧ Ordered P' T' ∧ EndStable χ P' T' := by
  classical
  have ht : T.Nonempty := Finset.card_pos.mp ((Nat.mul_pos (Nat.succ_pos p) hq).trans_le hT)
  let v := T.min' ht
  have hv : v ∈ T := Finset.min'_mem _ _
  have hvP : v ∉ P := fun h => (Nat.lt_irrefl _) (ord v h v hv)
  let P' := insert v P
  have hp' : P'.card = P.card+1 := Finset.card_insert_of_notMem hvP
  let T₀ := T.erase v
  let D := {s : Finset ℕ // s ∈ P'.powerset} → C
  have hd : Fintype.card D ≤ p := by
    rw [show Fintype.card D = Fintype.card C^(2^P'.card) by simp [D]]
    exact (Nat.pow_le_pow_right Fintype.card_pos (Nat.pow_le_pow_right (by decide)
      (by omega : P'.card ≤ M))).trans hp
  have hsize : p*q ≤ T₀.card := by
    have hce : T₀.card = T.card-1 := Finset.card_erase_of_mem hv
    rw [hce] 
    have hh : (p+1)*q = p*q+q := by ring
    omega
  obtain ⟨T',hsub,hcard,hmono⟩ := finite_pigeonhole (C:=D)
    (fun x s => χ (insert x s.val)) T₀ hd hq hsize Fintype.card_pos
  have hTsub : T' ⊆ T := hsub.trans (Finset.erase_subset _ _)
  have hlt (x : ℕ) (hx : x ∈ T') : v < x :=
    lt_of_le_of_ne (Finset.min'_le _ _ (hTsub hx)) (Ne.symm (Finset.mem_erase.mp (hsub hx)).1)
  have hUnion : P' ∪ T' ⊆ P ∪ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (hTsub hx)
  refine ⟨P',T',Finset.subset_insert _ _,hp',hUnion,hcard,?_ ,?_⟩
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hlt _ hb
    · exact ord _ ha _ (hTsub hb)
  intro s hs hne x hx hxgt y hy hygt
  by_cases hsP : s ⊆ P
  · exact stab s hsP hne x (hUnion hx) hxgt y (hUnion hy) hygt
  have hvs : v ∈ s := by
    by_contra h
    apply hsP
    intro a ha
    exact (Finset.mem_insert.mp (hs ha)).resolve_left (fun e => h (e ▸ ha))
  have inTail (z : ℕ) (hz : z ∈ P' ∪ T') (hvg : v < z) : z ∈ T' := by
    rcases Finset.mem_union.mp hz with he | he
    · rcases Finset.mem_insert.mp he with rfl | he
      · omega
      · have := ord _ he _ hv
        omega
    · exact he
  exact congrFun (hmono x (inTail x hx (hxgt _ hvs)) y (inTail y hy (hygt _ hvs)))
    ⟨s,Finset.mem_powerset.mpr hs⟩

/-- Produce an end-homogeneous sequence of M vertices and one spare
vertex. Colouring of nonempty subsets of the prefix is stabilized. -/
private theorem end_sequence {C : Type} [Fintype C] [Nonempty C]
    (χ : Finset ℕ → C) (M p : ℕ) (hp : Fintype.card C^(2^M) ≤ p) :
    ∀ t : ℕ, ∀ P T : Finset ℕ, P.card+t = M → (p+1)^t ≤ T.card →
      Ordered P T → EndStable χ P T →
      ∃ U V, P ⊆ U ∧ U.card = M ∧ U ∪ V ⊆ P ∪ T ∧ 0 < V.card ∧
        Ordered U V ∧ EndStable χ U V := by
  intro t
  induction t with
  | zero =>
    intro P T hP hT ho hs
    exact ⟨P,T,Finset.Subset.rfl,by omega,Finset.Subset.rfl,by simpa using hT,ho,hs⟩
  | succ t ih =>
    intro P T hP hT ho hs
    have hq : 0 < (p+1)^t := by positivity
    rw [pow_succ,mul_comm] at hT
    obtain ⟨P',T',hPP,hpc,hsub,ht,ho',hs'⟩ :=
      end_step χ P T M p ((p+1)^t) hp hq (by omega) hT ho hs
    obtain ⟨U,V,hPU,hu,huv,hv,ho'',hs''⟩ := ih P' T' (by omega) ht ho' hs'
    exact ⟨U,V,hPP.trans hPU,hu,huv.trans hsub,hv,ho'',hs''⟩

/-- Numerical arity step, using a homogeneous prefix and one spare point. -/
def ramseyStep (c m : ℕ) : ℕ := (c^(2^m)+1)^m

/-- Ramsey majorant: the arity-zero bound is the requested size, the
arity-one bound is c*m, and each higher step is end-homogeneous fusion. -/
def ramseyBudget (k m c : ℕ) : ℕ := (ramseyStep c)^[k] m

theorem ramseyStep_self (c : ℕ) (hc : 0 < c) (m : ℕ) : m ≤ ramseyStep c m := by
  have h : 2 ≤ c^(2^m)+1 := by have : 0 < c^(2^m) := Nat.pow_pos hc; omega
  exact (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.pow_le_pow_left h _)

theorem ramseyBudget_ge (k m c : ℕ) (hc : 0 < c) : m ≤ ramseyBudget k m c :=
  Function.id_le_iterate_of_id_le (ramseyStep_self c hc) k m

/-- Quantitative finite Ramsey theorem for finsets of natural numbers,
with the palette cardinality as a numerical parameter. -/
theorem finiteRamsey_bounded (k m : ℕ) (C : Type) [Fintype C] [Nonempty C]
    (T : Finset ℕ) (hT : ramseyBudget k m (Fintype.card C) ≤ T.card)
    (χ : Finset ℕ → C) :
    ∃ U ⊆ T, U.card = m ∧ ∀ s ⊆ U, ∀ t ⊆ U,
      s.card = k → t.card = k → χ s = χ t := by
  classical
  induction k generalizing T χ with
  | zero =>
    obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq (by simpa [ramseyBudget] using hT)
    exact ⟨U,hU,hu,fun s _ t _ hs ht => by rw [Finset.card_eq_zero.mp hs,Finset.card_eq_zero.mp ht]⟩
  | succ k ih =>
    let c := Fintype.card C
    let M := ramseyBudget k m c
    let p := c^(2^M)
    have hsize : (p+1)^M ≤ T.card := by
      change ramseyStep c M ≤ T.card
      rw [show ramseyStep c M = ramseyBudget (k+1) m c by simp [M,ramseyBudget,Function.iterate_succ_apply']]
      exact hT
    by_cases hk : k = 0
    · subst k
      have hm : M = m := rfl
      by_cases h0 : m = 0
      · exact ⟨∅,Finset.empty_subset _,by simp [h0],fun s hs t ht hs' ht' => by
          have : s = ∅ := Finset.subset_empty.mp hs
          simp [this] at hs'⟩
      have hc : 0 < c := Fintype.card_pos
      have hp : c ≤ p := Nat.le_pow (Nat.pow_pos (by decide))
      have hcm : c*m ≤ (p+1)^M := by
        rw [hm]
        rcases m with _ | m
        · simp
        · rw [pow_succ]
          have hbase : 2 ≤ p+1 := by omega
          have hh : m+1 ≤ (p+1)^m :=
            (Nat.lt_two_pow_self (n:=m)).trans_le (Nat.pow_le_pow_left hbase _) 
          exact (Nat.mul_le_mul (show c ≤ p+1 by omega) hh).trans (by rw [mul_comm])
      obtain ⟨U,hU,hu,hmono⟩ := finite_pigeonhole (fun x => χ {x}) T le_rfl (by omega : 0 < m)
        (hcm.trans hsize) hc
      obtain ⟨V,hV,hv⟩ := Finset.exists_subset_card_eq hu
      refine ⟨V,hV.trans hU,hv,fun s hs t ht hs' ht' => ?_⟩
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hs'
      obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp ht'
      exact hmono x (hV (hs (by simp))) y (hV (ht (by simp)))
    obtain ⟨U,V,_,hu,hsub,hv,ho,hs⟩ :=
      end_sequence χ M p le_rfl M ∅ T (by simp) hsize
        (by simp [Ordered]) (by simp [EndStable])
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hv
    obtain ⟨W,hW,hw,hcol⟩ := ih U (by rw [hu]) (fun s => χ (insert z s))
    have hUT : U ⊆ T := by
      intro x hx
      simpa using hsub (Finset.mem_union_left _ hx)
    refine ⟨W,hW.trans hUT,hw,?_⟩
    intro s hss t htt hsc htc
    have key (s : Finset ℕ) (hss : s ⊆ W) (hsc : s.card = k+1) :
        ∃ s' ⊆ W, s'.card = k ∧ χ s = χ (insert z s') := by
      have hn : s.Nonempty := Finset.card_pos.mp (by omega)
      let x := s.max' hn
      have hx : x ∈ s := Finset.max'_mem _ _
      let s' := s.erase x
      have hc' : s'.card = k := by rw [Finset.card_erase_of_mem hx,hsc]; omega
      have hss' : s' ⊆ W := (Finset.erase_subset _ _).trans hss
      have hlt (a : ℕ) (ha : a ∈ s') : a < x :=
        lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
      have hh := hs s' (hss'.trans hW) (Finset.card_pos.mp (by omega)) x
        (Finset.mem_union_left _ (hW (hss hx))) hlt z (Finset.mem_union_right _ hz)
        (fun a ha => ho _ (hW (hss' ha)) _ hz)
      exact ⟨s',hss',hc',by rw [← Finset.insert_erase hx]; exact hh⟩
    obtain ⟨s',hs',hcs',es⟩ := key s hss hsc
    obtain ⟨t',ht',hct',et⟩ := key t htt htc
    exact es.trans ((hcol s' hs' t' ht' hcs' hct').trans et.symm)

theorem primrec_ramseyBudget :
    Primrec (fun p : ℕ × ℕ × ℕ => ramseyBudget p.1 p.2.1 p.2.2) := by
  unfold ramseyBudget ramseyStep
  have hc : Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.nat_iterate Primrec.fst (Primrec.fst.comp Primrec.snd)
    (primrec_pow.comp (Primrec.succ.comp (primrec_pow.comp hc
      (primrec_pow.comp (Primrec.const 2) Primrec.snd))) Primrec.snd)

open ArithmeticLayer in
theorem layer_ramseyBudget :
    ArithmeticLayer 1 (fun p : ℕ × ℕ × ℕ => ramseyBudget p.1 p.2.1 p.2.2) := by
  unfold ramseyBudget ramseyStep
  exact .iterate fst (fst.comp snd)
    (((snd.comp (snd.comp fst)).pow ((natConst 2).pow snd)).succ.pow snd)

end Equipartitions
