module

public import Equipartitions.HalesJewett.PrescribedDensity

/-! # The uniform partite lemma by full blocks and residues -/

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


/-- A word with specified positive multiplicities beginning with each
letter once, in the order of the alphabet. -/
private theorem identity_prefix {d Z : ℕ} (r : Fin d → ℕ)
    (hr : ∀ a, 0 < r a) (hs : ∑ a, r a = Z) (h : d ≤ Z) :
    ∃ z : Word (Fin d) Z, (∀ a, z (Fin.castLE h a) = a) ∧ content z = r := by
  classical
  let e : Fin Z ≃ (Σ a, Fin (r a)) :=
    ((Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sigma, hs]))).symm
  let f (i : Fin d) := e (Fin.castLE h i)
  let g (i : Fin d) : Σ a, Fin (r a) := ⟨i,⟨0,hr i⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin Z => x.val) (e.injective h))
  have hg : Function.Injective g := fun i j h => congrArg Sigma.fst h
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

/-- Flatten a variable word's full blocks, retaining tail labels at all
variable positions. The constant content is independent of evaluation. -/
def fullBlock {d : ℕ} {J : Type} (b : (J → Fin d) ⊕ Equiv.Perm J) (j : J) :
    Fin d ⊕ J := b.elim (fun v => .inl (v j)) (fun g => .inr (g.symm j))

private theorem fullBlock_right {d M : ℕ} {J : Type} [Fintype J]
    (w : VariableWord (J → Fin d) (Equiv.Perm J) M) (j : J) :
    content (fun ij : Fin M × J => fullBlock (w ij.1) ij.2) (.inr j) =
      variableCount w := by
  classical
  unfold content variableCount
  rw [count.prod, count_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hw : w i with
  | inl a => simp [fullBlock,hw,isVariable]
  | inr g =>
    have eq : count (fun x : J => g.symm x = j) = 1 := by
      rw [count.eq_of_iff (q:=fun x => x = g j) (fun x => g.symm_apply_eq)]
      simp [count]
    simpa [fullBlock,hw,isVariable] using eq

private theorem fullBlock_eval_content {d M : ℕ} {J : Type} [Fintype J]
    (w : VariableWord (J → Fin d) (Equiv.Perm J) M) (u : J → Fin d) (a : Fin d) :
    let _ := wordAction J (Fin d)
    content (fun ij : Fin M × J => eval (actionFamily (Equiv.Perm J) (J → Fin d)) w u ij.1 ij.2) a =
      content (fun ij : Fin M × J => fullBlock (w ij.1) ij.2) (.inl a) +
        variableCount w * content u a := by
  classical
  dsimp only
  unfold content variableCount
  rw [count.prod, count.prod, count_eq_sum (fun i => isVariable (w i)), Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hw : w i with
  | inl b => simp [eval, fullBlock, hw, isVariable]
  | inr g =>
    have he : count (fun x : J => u (g.symm x) = a) =
        count (fun x : J => u x = a) :=
      count.congr g.symm (fun _ => Iff.rfl)
    simp [eval, actionFamily, fullBlock, hw, isVariable]
    exact he

/-- Full-block residue proof of the partite lemma, with variable density
(m+1)/(m+2) where m is the number of tail positions. -/
theorem partite (d : ℕ) [NeZero d] (J K C : Type) [Fintype J] [Nonempty J]
    [Fintype K] [Fintype C] [Nonempty C] :
    ∃ N : ℕ, ∃ h : d < N, ∀ χ : Word K N → C,
      ∃ π : Fin N → Fin d ⊕ J, Uniform π ∧
        (∀ i, π (Fin.castLE h.le i) = .inl i) ∧
        ∀ (f : Fin d → K), Function.Surjective f → ∀ u v : J → K,
          content u = content v →
          χ (Sum.elim f u ∘ π) = χ (Sum.elim f v ∘ π) := by
  classical
  let : MulAction (Equiv.Perm J) (J → Fin d) := wordAction J (Fin d)
  let m := Fintype.card J
  have mp : 0 < m := Fintype.card_pos
  have dp : 0 < d := NeZero.pos _
  let α : ℚ := ((m : ℚ)+1)/((m : ℚ)+2)
  have ap : 0 < α := by unfold α; positivity
  have al : α < 1 := (div_lt_one (by positivity : 0 < (m:ℚ)+2)).2 (by linarith)
  let eC := Fintype.equivFin ((Fin d → K) → C)
  obtain ⟨M,hM,H⟩ := prescribedDensity (Equiv.Perm J) (J → Fin d) α ap al
    _ 0 (Fintype.card_pos (α:=(Fin d → K) → C))
  let z0 : Word (J → Fin d) 0 := Fin.elim0
  obtain ⟨w0,_,hd0,_,_,_⟩ := H (fun _ => eC (fun _ => Classical.arbitrary C)) z0
  let V := variableCount w0
  let B := M - V
  have vM : V ≤ M := by
    simpa [V,variableCount,Nat.card_fin] using count.le_card (fun i => isVariable (w0 i))
  have hmass (w : VariableWord (J → Fin d) (Equiv.Perm J) M) (hd : density w = α) :
      variableCount w = V := by
    let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    exact_mod_cast (((density_eq_iff w α).1 hd).trans ((density_eq_iff w0 α).1 hd0).symm)
  have hVB : V = (m+1)*B := by
    let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    have hq := (density_eq_iff w0 α).1 hd0
    rw [Nat.card_fin] at hq
    change (V:ℚ) = α * M at hq
    have hh := (eq_div_iff (by positivity : (m:ℚ)+2 ≠ 0)).mp (show (V:ℚ) = ((m:ℚ)+1) * M / ((m:ℚ)+2) by simpa [α,div_mul_eq_mul_div] using hq)
    have hb : (B:ℚ) = (M:ℚ) - V := by simp [B,Nat.cast_sub vM]
    have h : (V:ℚ) = ((m:ℚ)+1)*B := by rw [hb]; nlinarith
    exact_mod_cast h
  have bp : 0 < B := by
    by_contra! h
    have hb : B = 0 := by omega
    rw [hb,mul_zero] at hVB
    omega
  have slack : m*B < V := by rw [hVB]; nlinarith
  let Z := d*V - m*B
  have hdZ : d ≤ Z := by
    have : 1 ≤ V - m*B := by omega
    have hz : d ≤ d*(V-m*B) := by nlinarith
    rw [Nat.mul_sub_left_distrib] at hz
    dsimp [Z]
    have hh : m*B ≤ d*(m*B) := by simpa using Nat.mul_le_mul_right (m*B) dp
    exact hz.trans (Nat.sub_le_sub_left hh _)
  let N := (d+m)*V
  have hlen : Z+M*m = N := by
    have hn : m*B ≤ d*V := by nlinarith
    have hB : B + V = M := Nat.sub_add_cancel vM
    have hmul : m*B + m*V = M*m := by rw [← Nat.mul_add,hB,Nat.mul_comm]
    have hZ : Z + m*B = d*V := Nat.sub_add_cancel hn
    dsimp only [N]
    rw [Nat.add_mul]
    omega
  have hN : d < N := by nlinarith
  let e : Fin Z ⊕ (Fin M × J) ≃ Fin N :=
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin J)).trans finProdFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr hlen))
  have e_left (a : Fin d) : e (.inl (Fin.castLE hdZ a)) = Fin.castLE hN.le a := rfl
  let valid (r : Fin d → ℕ) := (∀ a, r a < V) ∧ ∑ a, r a = m*B
  have padExists (r : Fin d → ℕ) (h : valid r) :
      ∃ z : Word (Fin d) Z, (∀ a, z (Fin.castLE hdZ a) = a) ∧
        ∀ a, content z a = V-r a := by
    have hsum : ∑ a, (V-r a) = Z := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun a _ => (h.1 a).le)]
      simp [Z,h.2]
    obtain ⟨z,hz,hc⟩ := identity_prefix (fun a => V-r a) (fun a => Nat.sub_pos_of_lt (h.1 a)) hsum hdZ
    exact ⟨z,hz,fun a => congrFun hc a⟩
  let pad (r : Fin d → ℕ) : Word (Fin d) Z :=
    if h : valid r then (padExists r h).choose else fun _ => 0
  have pad_spec (r : Fin d → ℕ) (h : valid r) :
      (∀ a, pad r (Fin.castLE hdZ a) = a) ∧ ∀ a, content (pad r) a = V-r a := by
    simpa [pad,dite_eq_left h] using (padExists r h).choose_spec
  refine ⟨N,hN,fun χ => ?_⟩
  let flat (u : Word (J → Fin d) M) (p : Fin M × J) := u p.1 p.2
  let residues (u : Word (J → Fin d) M) (a : Fin d) := content (flat u) a % V
  let col (u : Word (J → Fin d) M) :=
    eC (fun f => χ (f ∘ Sum.elim (pad (residues u)) (flat u) ∘ e.symm))
  obtain ⟨w,_,hd,hmono,_,_⟩ := H col z0
  let blocks (p : Fin M × J) := fullBlock (w p.1) p.2
  let c (a : Fin d) := content blocks (.inl a)
  have hr (j : J) : content blocks (.inr j) = V :=
    (fullBlock_right w j).trans (hmass w hd)
  have ctotal : ∑ a, c a = m*B := by
    have ht := content_total blocks
    rw [Fintype.sum_sum_type] at ht
    change (∑ a, c a) + (∑ j, content blocks (.inr j)) = _ at ht
    simp only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at ht
    change _ + m*V = M*m at ht
    have hB : B + V = M := Nat.sub_add_cancel vM
    have hmul : m*B + m*V = M*m := by rw [← Nat.mul_add,hB,Nat.mul_comm]
    omega
  have cv : valid c := by
    refine ⟨fun a => lt_of_le_of_lt ?_ slack,ctotal⟩
    rw [← ctotal]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have same (u : J → Fin d) :
      residues (eval (actionFamily (Equiv.Perm J) (J → Fin d)) w u) = c := by
    funext a
    unfold residues flat
    rw [fullBlock_eval_content w u a,hmass w hd]
    change (c a + V*content u a) % V = c a
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (cv.1 a)]
  let π := Sum.elim (Sum.inl ∘ pad c) blocks ∘ e.symm
  have countπ (a : Fin d ⊕ J) : content π a = V := by
    have he : content π = content (Sum.elim (Sum.inl ∘ pad c) blocks) := by
      unfold π
      exact content_reindex _ e.symm
    rw [he]
    change count (fun i : Fin Z ⊕ (Fin M × J) => Sum.elim (Sum.inl ∘ pad c) blocks i = a) = V
    rw [count.sum]
    cases a with
    | inl a =>
      change count (fun i => Sum.inl (pad c i) = (Sum.inl a : Fin d ⊕ J)) + c a = V
      have hh := (pad_spec c cv).2 a
      simp only [Sum.inl.injEq]
      change content (pad c) a + c a = V
      rw [hh]
      exact Nat.sub_add_cancel (cv.1 a).le
    | inr j =>
      simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,reduceCtorEq,count.false_count,zero_add]
      exact hr j
  refine ⟨π,fun a b => (countπ a).trans (countπ b).symm,?_ ,?_⟩
  · intro a
    change Sum.elim (Sum.inl ∘ pad c) blocks (e.symm _) = _
    rw [← e_left, e.symm_apply_apply]
    exact congrArg Sum.inl ((pad_spec c cv).1 a)
  intro f hf u v huv
  obtain ⟨s,hs⟩ := hf.hasRightInverse
  have hcontent : content (s ∘ u) = content (s ∘ v) := by
    obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 huv
    exact (content_eq_iff _ _).2 ⟨p,congrArg (s ∘ ·) hp⟩
  have hh (t : J → K) :
      f ∘ Sum.elim (pad (residues (eval (actionFamily (Equiv.Perm J) (J → Fin d)) w (s ∘ t))))
        (flat (eval (actionFamily (Equiv.Perm J) (J → Fin d)) w (s ∘ t))) ∘ e.symm =
      Sum.elim f t ∘ π := by
    rw [same]
    funext i
    unfold π
    cases he : e.symm i with
    | inl a => simp [he]
    | inr p =>
      cases hw : w p.1 with
      | inl a => simp [he,blocks,fullBlock,flat,eval,hw]
      | inr g =>
        simp [he,blocks,fullBlock,flat,eval,hw,actionFamily]
        exact hs _
  have mono := congrFun (eC.injective (hmono _ _ ((word_orbit_iff _ _).2 hcontent))) f
  change χ _ = χ _ at mono
  rw [hh u,hh v] at mono
  exact mono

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
