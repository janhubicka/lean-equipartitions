module

public import Equipartitions.HalesJewett.PrescribedDensity

/-! # The uniform partite lemma by reading one coordinate in each block -/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- Count a letter after merging classes. -/
theorem content_comp {I B A : Type*} [Fintype I] [Fintype B] [DecidableEq A]
    (f : B → A) (v : I → B) (a : A) :
    content (f ∘ v) a = ∑ b, if f b = a then content v b else 0 := by
  classical
  simp only [content, count_eq_sum, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (v i)]
  · simp
  · intro b _ h; simp [Ne.symm h]
  · simp

theorem content_total {I B : Type*} [Fintype I] [Fintype B] (v : I → B) :
    ∑ b, content v b = Fintype.card I := by
  classical
  simp only [content, count_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- All fibres have a common size. -/
def Uniform {I B : Type*} (v : I → B) : Prop := ∀ a b, content v a = content v b

section
variable {d n : ℕ} {J : Type} [Fintype J]

/-- At a constant use its value at j; at a variable use the source of j. -/
def readAt (d : ℕ) (j : J) : (J → Fin d) ⊕ Equiv.Perm J → Fin d ⊕ J :=
  Sum.map (fun v => v j) (fun g => g.symm j)

theorem readAt_uniform [NeZero d] [Nonempty J] (j : J)
    (w : VariableWord (J → Fin d) (Equiv.Perm J) n)
    (hc : ∀ a b, symbolCount w (.inl a) = symbolCount w (.inl b))
    (hv : ∀ a b, symbolCount w (.inr a) = symbolCount w (.inr b))
    (hd : variableCount w * (d + Fintype.card J) = Fintype.card J * n) :
    Uniform (readAt d j ∘ w) := by
  classical
  let π := readAt d j ∘ w
  have inv (e : Equiv.Perm ((J → Fin d) ⊕ Equiv.Perm J))
      (he : ∀ x, symbolCount w x = symbolCount w (e x))
      (a b : Fin d ⊕ J) (h : ∀ x, readAt d j x = a ↔ readAt d j (e x) = b) :
      content π a = content π b := by
    unfold π
    rw [content_comp, content_comp]
    apply Fintype.sum_equiv e
    intro x
    simp only [h x, show content w x = content w (e x) from he x]
  have hl (a b : Fin d) : content π (.inl a) = content π (.inl b) := by
    apply inv (Equiv.sumCongr (Equiv.arrowCongr (Equiv.refl J) (Equiv.swap a b)) (Equiv.refl _))
    · rintro (x|x)
      · exact hc _ _
      · rfl
    rintro (x|x)
    · change Sum.inl (x j) = (Sum.inl a : Fin d ⊕ J) ↔
        Sum.inl (Equiv.swap a b (x j)) = (Sum.inl b : Fin d ⊕ J)
      simp [← Equiv.eq_symm_apply]
    · simp [readAt]
  have hr (a b : J) : content π (.inr a) = content π (.inr b) := by
    apply inv (Equiv.sumCongr (Equiv.refl _) (Equiv.mulRight (Equiv.swap a b)))
    · rintro (x|x)
      · rfl
      · exact hv _ _
    rintro (x|x)
    · simp [readAt]
    · change Sum.inr (x.symm j) = (Sum.inr a : Fin d ⊕ J) ↔
        Sum.inr ((x * Equiv.swap a b).symm j) = (Sum.inr b : Fin d ⊕ J)
      simp [← Equiv.eq_symm_apply]
  have right : Fintype.card J * content π (.inr j) = variableCount w := by
    have H : ∑ a, content π (.inr a) = variableCount w := by
      unfold content variableCount
      simp only [count_eq_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      cases h : w i <;> simp [π, readAt, h]
    simpa [hr _ j] using H
  have total := content_total π
  rw [Fintype.sum_sum_type] at total
  simp only [hl _ 0, hr _ j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at total
  have eq : content π (.inl 0) = content π (.inr j) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card J * d from Nat.mul_pos Fintype.card_pos (NeZero.pos d))
    rw [← right, ← congrArg (fun x => Fintype.card J * x) total] at hd
    nlinarith
  intro a b
  change content π a = content π b
  cases a <;> cases b <;> simp [hl _ 0, hr _ j, eq]

/-- The group-action input at a specified length for tail stabilization. -/
def TailInputAt (d n : ℕ) (J K C : Type) [Fintype J] [Fintype K] [Fintype C] : Prop := by
  classical
  let : MulAction (Equiv.Perm J) (J → Fin d) := wordAction J (Fin d)
  exact
    let α : ℚ := Fintype.card J / ((d : ℚ) + Fintype.card J)
    ∀ (χ : Word (J → Fin d) n → Fin (Fintype.card ((Fin d → K) → C)))
      (z : Word (J → Fin d) d),
      ∃ v : VariableWord (J → Fin d) (Equiv.Perm J) n,
        HasPrefix v z ∧ density v = α ∧
        (∀ x y : J → Fin d, (MulAction.orbitRel (Equiv.Perm J) (J → Fin d)).r x y →
          χ (eval (actionFamily (Equiv.Perm J) (J → Fin d)) v x) =
          χ (eval (actionFamily (Equiv.Perm J) (J → Fin d)) v y)) ∧
        (∀ g : Equiv.Perm J, (symbolCount v (.inr g) : ℚ) =
          α * (n : ℚ) / (Fintype.card (Equiv.Perm J) : ℚ)) ∧
        (∀ a : J → Fin d, (symbolCount v (.inl a) : ℚ) =
          (1-α) * (n : ℚ) / (Fintype.card (J → Fin d) : ℚ))

/-- Tail stabilization uses precisely the witness length of its single
prescribed-density input. -/
theorem tailStabilization_at (d : ℕ) [NeZero d] (J K C : Type) [Fintype J] [Nonempty J]
    [Fintype K] [Fintype C] [Nonempty C] {n : ℕ} (h : d < n)
    (H : TailInputAt d n J K C) :
    ∀ χ : Word K n → C,
      ∃ π : Fin n → Fin d ⊕ J, Uniform π ∧
        (∀ i, π (Fin.castLE h.le i) = .inl i) ∧
        ∀ (f : Fin d → K) (u v : J → K),
          (∀ j, ∃ i, f i = u j) → (∀ j, ∃ i, f i = v j) → content u = content v →
          χ (Sum.elim f u ∘ π) = χ (Sum.elim f v ∘ π) := by
  classical
  let : MulAction (Equiv.Perm J) (J → Fin d) := wordAction J (Fin d)
  let j := Classical.arbitrary J
  let e := Fintype.equivFin ((Fin d → K) → C)
  let α : ℚ := Fintype.card J / ((d : ℚ) + Fintype.card J)
  unfold TailInputAt at H
  dsimp only at H
  intro χ
  let col (u : Word (J → Fin d) n) := e (fun f => χ (fun i => f (u i j)))
  obtain ⟨w,⟨_,hz⟩,hd,hm,hv,hc⟩ := H col (fun i _ => i)
  let π := readAt d j ∘ w
  refine ⟨π, readAt_uniform j w ?_ ?_ ?_, ?_, ?_⟩
  · intro a b; exact_mod_cast (hc a).trans (hc b).symm
  · intro a b; exact_mod_cast (hv a).trans (hv b).symm
  · have Hn := Nat.zero_lt_of_lt h
    let : Nonempty (Fin n) := ⟨⟨0,Hn⟩⟩
    have H' := (density_eq_iff _ _).mp hd
    rw [Nat.card_fin] at H'
    -- The definition of TailInputAt has already unfolded the density.
    field_simp at H'
    have hq : (variableCount w : ℚ) * (d + (Fintype.card J : ℚ)) = Fintype.card J * (n:ℚ) := by
      linarith
    exact_mod_cast hq
  · intro i; simp [π, hz, readAt]
  intro f u v hu hv huv
  let s (a : K) : Fin d := if h : ∃ i, f i = a then h.choose else 0
  have hs (a : K) (h : ∃ i, f i = a) : f (s a) = a := by
    unfold s; rw [dite_eq_left h]; exact h.choose_spec
  have lift (u : J → K) (hu : ∀ j, ∃ i, f i = u j) :
      (fun i => f (eval (actionFamily (Equiv.Perm J) (J → Fin d)) w (s ∘ u) i j)) =
        Sum.elim f u ∘ π := by
    funext i
    cases hw : w i with
    | inl a => simp [eval, π, readAt, hw]
    | inr g =>
      simp only [eval, π, readAt, Function.comp_apply, hw, Sum.map_inr, Sum.elim_inr]
      exact hs _ (hu (g.symm j))
  obtain ⟨p,hp'⟩ := (content_eq_iff u v).mp huv
  have he : content (s ∘ u) = content (s ∘ v) :=
    (content_eq_iff _ _).mpr ⟨p, by rw [← hp']; rfl⟩
  have key := congrFun (e.injective (hm _ _ ((word_orbit_iff _ _).mpr he))) f
  change χ (fun i => f (eval _ w (s ∘ u) i j)) = χ (fun i => f (eval _ w (s ∘ v) i j)) at key
  rwa [lift u hu, lift v hv] at key

/-- The suffix positions may be any finite type. Only one entry of each
block is needed because the formal permutation symbols are equidistributed. -/
theorem tailStabilization (d : ℕ) [NeZero d] (J K C : Type) [Fintype J] [Nonempty J]
    [Fintype K] [Fintype C] [Nonempty C] :
    ∃ n : ℕ, ∃ h : d < n, ∀ χ : Word K n → C,
      ∃ π : Fin n → Fin d ⊕ J, Uniform π ∧
        (∀ i, π (Fin.castLE h.le i) = .inl i) ∧
        ∀ (f : Fin d → K) (u v : J → K),
          (∀ j, ∃ i, f i = u j) → (∀ j, ∃ i, f i = v j) → content u = content v →
          χ (Sum.elim f u ∘ π) = χ (Sum.elim f v ∘ π) := by
  classical
  let : MulAction (Equiv.Perm J) (J → Fin d) := wordAction J (Fin d)
  let j := Classical.arbitrary J
  let e := Fintype.equivFin ((Fin d → K) → C)
  let α : ℚ := Fintype.card J / ((d : ℚ) + Fintype.card J)
  have dp : 0 < d := NeZero.pos _
  have hp : 0 < α := by unfold α; positivity
  have ha : α < 1 := (div_lt_one (by positivity : 0 < (d:ℚ) + Fintype.card J)).mpr
    (by have : (0:ℚ) < d := by positivity
        linarith)
  obtain ⟨n,h,H⟩ := prescribedDensity (Equiv.Perm J) (J → Fin d) α hp ha
    _ d (Fintype.card_pos (α:=(Fin d → K) → C))
  exact ⟨n,h,tailStabilization_at d J K C h H⟩


/-- The suffix positions may be any finite type. Only one entry of each
block is needed because the formal permutation symbols are equidistributed. -/
theorem partite (d : ℕ) [NeZero d] (J K C : Type) [Fintype J] [Nonempty J]
    [Fintype K] [Fintype C] [Nonempty C] :
    ∃ n : ℕ, ∃ h : d < n, ∀ χ : Word K n → C,
      ∃ π : Fin n → Fin d ⊕ J, Uniform π ∧
        (∀ i, π (Fin.castLE h.le i) = .inl i) ∧
        ∀ (f : Fin d → K), Function.Surjective f → ∀ u v : J → K,
          content u = content v →
          χ (Sum.elim f u ∘ π) = χ (Sum.elim f v ∘ π) := by
  obtain ⟨n,h,H⟩ := tailStabilization d J K C
  refine ⟨n,h,fun χ => ?_⟩
  obtain ⟨π,hπ,hfix,hcol⟩ := H χ
  exact ⟨π,hπ,hfix,fun f hf u v h => hcol f u v (fun j => hf _) (fun j => hf _) h⟩

end

/-- The partite lemma with the initial segment and divisibility explicit. -/
theorem partiteFin {d n : ℕ} (hd : 0 < d) (h : d ≤ n) (K C : Type)
    [Fintype K] [Fintype C] [Nonempty C] :
    ∃ N : ℕ, ∃ H : d ≤ N, n ∣ N ∧ ∀ χ : Word K N → C,
      ∃ π : Fin N → Fin n, Uniform π ∧ Function.Surjective π ∧
        (∀ i, π (Fin.castLE H i) = Fin.castLE h i) ∧
        ∀ x y : Word K n, content x = content y →
          x ∘ Fin.castLE h = y ∘ Fin.castLE h →
          Function.Surjective (x ∘ Fin.castLE h) → χ (x ∘ π) = χ (y ∘ π) := by
  classical
  by_cases he : d = n
  · subst n
    refine ⟨d,h,dvd_refl _,fun χ => ⟨id,?_,Function.surjective_id,fun _ => rfl,?_⟩⟩
    · intro a b; simp [content, count_eq_sum]
    · intro x y _ hh _
      have hxy : x = y := funext fun i => congrFun hh i
      rw [hxy]
  let : NeZero d := ⟨hd.ne'⟩
  let : Nonempty (Fin (n-d)) := ⟨⟨0,by omega⟩⟩
  let e : Fin d ⊕ Fin (n-d) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have el (i : Fin d) : e (.inl i) = Fin.castLE h i := rfl
  obtain ⟨N,H,W⟩ := partite d (Fin (n-d)) K C
  have bal (p : Fin N → Fin d ⊕ Fin (n-d)) (hp : Uniform p) : Uniform (e ∘ p) := by
    intro a b
    have eq (a : Fin n) : content (e ∘ p) a = content p (e.symm a) :=
      count.eq_of_iff fun i => (e.eq_symm_apply).symm
    rw [eq,eq]; apply hp
  have total (π : Fin N → Fin n) (hu : Uniform π) (i : Fin n) : n * content π i = N := by
    simpa only [hu _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] using content_total π
  refine ⟨N,H.le,?_,fun χ => ?_⟩
  · obtain ⟨p,hp,_⟩ := W (fun _ => Classical.arbitrary C)
    exact ⟨_,(total _ (bal p hp) ⟨0,hd.trans_le h⟩).symm⟩
  obtain ⟨p,hp,hfix,hcol⟩ := W χ
  refine ⟨e ∘ p,bal p hp,?_,fun i => by simp [hfix,el],?_⟩
  · intro a
    have hz := total _ (bal p hp) a
    by_contra ha
    have hc : content (e ∘ p) a = 0 := by
      unfold content; apply (count.eq_of_iff (q:=fun _ => False) (fun i => iff_false_intro (not_exists.mp ha i))).trans; exact count.false_count
    rw [hc,mul_zero] at hz
    omega
  intro x y hc hf hs
  let tail (z : Word K n) := (z ∘ e) ∘ Sum.inr
  have split (z : Word K n) (a : K) :
      content z a = content (z ∘ Fin.castLE h) a + content (tail z) a := by
    rw [← content_reindex z e]
    exact count.sum _
  have ht : content (tail x) = content (tail y) := by
    funext a
    have hh := congrFun hc a
    change content x a = content y a at hh
    rw [split,split y,hf] at hh
    exact Nat.add_left_cancel hh
  have join (z : Word K n) : Sum.elim (z ∘ Fin.castLE h) (tail z) = z ∘ e := by
    funext i; cases i <;> rfl
  have key := hcol _ hs _ _ ht
  rw [join,hf,join] at key
  exact key

end Equipartitions
