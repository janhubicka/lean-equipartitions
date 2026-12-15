module

public import Equipartitions.Dual

/-! # Equipartitions from the ordinary finite dual Ramsey theorem

Partitions are represented by their class maps numbered in order of first
occurrence. Coarsening is composition with another such surjection.
The ordinary finite dual Ramsey theorem is proved in the Dual module.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions

theorem Uniform.scale {I B A : Type*} [Fintype I] [Fintype B] {v : I → B}
    (hv : Uniform v) (b : B) (f : B → A) (a : A) :
    content (f ∘ v) a = content v b * content f a := by
  classical
  rw [content_comp, show content f a = _ from count_eq_sum (fun x => f x = a), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [hv i b, mul_ite]

private theorem split_content {I J A : Type*} [Finite I] [Finite J]
    (v : I ⊕ J → A) (a : A) :
    content v a = content (v ∘ Sum.inl) a + content (v ∘ Sum.inr) a :=
  count.sum _

/-- Complete each row independently to a permutation of the class labels. -/
private theorem complete_rows {d D : ℕ} (hD : 0 < D) (E : Fin d → Fin D) :
    ∃ v : Fin d ⊕ (Fin d × Fin (D-1)) → Fin D,
      v ∘ Sum.inl = E ∧ ∀ a, content v a = d := by
  classical
  let e : Option (Fin (D-1)) ≃ Fin D :=
    Fintype.equivOfCardEq (by simp; omega)
  let r (i : Fin d) := e.trans (Equiv.swap (e none) (E i))
  refine ⟨Sum.elim E (fun p => r p.1 (some p.2)), rfl, fun a => ?_⟩
  rw [split_content]
  simp only [content, count_eq_sum, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin d, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := (r i).sum_comp (fun b => if b = a then 1 else (0 : ℕ))
      rw [Fintype.sum_option] at h
      simpa [r] using h
    _ = d := by simp

private theorem rigid_prefix {n d D : ℕ} (h : d ≤ n) (v : Fin n → Fin D)
    (hv : Rigid (v ∘ Fin.castLE h)) : Rigid v := by
  constructor
  · intro j
    obtain ⟨i,hi⟩ := hv.1 j
    exact ⟨_,hi⟩
  intro i j hij x hx
  by_cases hx' : x.val < d
  · obtain ⟨y,hy,he⟩ := hv.2 i j hij ⟨x.val,hx'⟩ hx
    exact ⟨Fin.castLE h y,hy,he⟩
  obtain ⟨y,hy⟩ := hv.1 i
  exact ⟨Fin.castLE h y,show y.val < x.val by omega,hy⟩

/-- Simultaneous ordered profiles (Theorem 3, first assertion).
The profile of the coarsening f ∘ P is content f divided by D. -/
theorem profiles (k D : ℕ) (hk : 0 < k) (hle : k ≤ D)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, D < n ∧ D ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin D) n, Rigid P ∧ Uniform P ∧
        ∀ f g : Fin D → Fin k, Rigid f → Rigid g → content f = content g →
          χ (f ∘ P) = χ (g ∘ P) := by
  classical
  have hD := hk.trans_le hle
  let : NeZero D := ⟨hD.ne'⟩
  by_cases h : D = 1
  · subst D
    have H : k = 1 := by omega
    subst k
    refine ⟨2, by decide, one_dvd _, fun _ => ⟨fun _ => 0, ⟨?_,?_⟩, ?_, ?_⟩⟩
    · exact fun a => ⟨0, Subsingleton.elim _ _⟩
    · intro i j h; exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ h)).elim
    · intro i j; rw [Subsingleton.elim i j]
    · intro f g _ _ _; rw [Subsingleton.elim f g]
  let B := Fin k → Fin (D+1)
  obtain ⟨d,hd,H⟩ := finiteDualRamsey k D hk hle (B → C)
  have dp := hD.trans_le hd
  let : NeZero d := ⟨dp.ne'⟩
  let J := Fin d × Fin (D-1)
  let : Nonempty J := ⟨(0,⟨0,by omega⟩)⟩
  obtain ⟨n,hn,W⟩ := partite d J (Fin k) C
  have solve (χ : Word (Fin k) n → C) :
      ∃ P : Word (Fin D) n, Rigid P ∧ Uniform P ∧
        ∀ f g : Fin D → Fin k, Rigid f → Rigid g → content f = content g →
          χ (f ∘ P) = χ (g ∘ P) := by
    obtain ⟨π,hπ,hfix,hcol⟩ := W χ
    let fits (x : Fin d → Fin k) (b : B) (u : J → Fin k) :=
      ∀ a, content x a + content u a = d * (b a).val
    let color (x : Fin d → Fin k) (b : B) :=
      if h : ∃ u, fits x b u then χ (Sum.elim x h.choose ∘ π) else Classical.arbitrary C
    obtain ⟨E,hE,mono⟩ := H color
    obtain ⟨v,head,rows⟩ := complete_rows hD E
    let P := v ∘ π
    have pref : P ∘ Fin.castLE hn.le = E := by
      funext i
      change v (π _) = _
      rw [hfix]; exact congrFun head i
    have bal : Uniform v := fun a b => (rows a).trans (rows b).symm
    refine ⟨P,rigid_prefix hn.le P (by rw [pref]; exact hE),?_,?_⟩
    · intro a b
      unfold P
      rw [hπ.scale (.inl 0), hπ.scale (.inl 0),rows,rows]
    intro f g hf hg he
    let b : B := fun a => ⟨content f a, Nat.lt_succ_of_le (by
      simpa only [content, Nat.card_fin] using count.le_card (fun i => f i = a))⟩
    have key (p : Fin D → Fin k) (hp : Rigid p) (eq : content f = content p) :
        color (p ∘ E) b = χ (p ∘ P) := by
      let u := (p ∘ v) ∘ Sum.inr
      have hh : (p ∘ v) ∘ Sum.inl = p ∘ E := congrArg (p ∘ ·) head
      have hu : fits (p ∘ E) b u := by
        intro a
        change _ = d * content f a
        rw [← hh, ← split_content (p ∘ v), bal.scale 0, rows, eq]
      have hex : ∃ y, fits (p ∘ E) b y := ⟨u,hu⟩
      unfold color
      rw [dite_eq_left hex]
      have same : content hex.choose = content u :=
        funext fun a => Nat.add_left_cancel ((hex.choose_spec a).trans (hu a).symm)
      rw [hcol _ (hp.1.comp hE.1) _ _ same]
      have hs : Sum.elim (p ∘ E) u = p ∘ v := by
        funext i
        cases i with
        | inl a => exact (congrFun hh a).symm
        | inr _ => rfl
      rw [hs]; rfl
    exact (key f hf rfl).symm.trans ((congrFun (mono f g hf hg) b).trans (key g hg he))
  obtain ⟨P,_,hP,_⟩ := solve (fun _ => Classical.arbitrary C)
  have mult := content_total P
  simp only [hP _ 0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at mult
  exact ⟨n,hd.trans_lt hn,⟨_,mult.symm⟩,solve⟩

theorem Uniform.size {n k : ℕ} {u : Word (Fin k) n} (hu : Uniform u) (i : Fin k) :
    k * content u i = n := by
  simpa only [hu _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using content_total u

/-- For an equipartition one may compare the actual class sizes instead
of the number of merged parts. -/
theorem Uniform.reflect {n D k : ℕ} {P : Word (Fin D) n} (hP : Uniform P)
    (hn : 0 < n) (i : Fin D) {f g : Fin D → Fin k}
    (eq : content (f ∘ P) = content (g ∘ P)) : content f = content g := by
  have pos : 0 < content P i := by
    by_contra! h
    have := hP.size i
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at this
    omega
  funext a
  apply Nat.mul_left_cancel pos
  rw [← hP.scale, ← hP.scale, eq]

/-- The homogeneous dual Ramsey theorem, with the ordinary finite dual
Ramsey theorem as the sole Ramsey input. -/
theorem homogeneous (k m : ℕ) (hk : 0 < k)
    (hm : 0 < m) (hkm : k ∣ m) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, m < n ∧ m ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin m) n, Rigid P ∧ Uniform P ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          Uniform (f ∘ P) → Uniform (g ∘ P) → χ (f ∘ P) = χ (g ∘ P) := by
  obtain ⟨n,hn,hd,H⟩ := profiles k m hk (Nat.le_of_dvd hm hkm) C
  refine ⟨n,hn,hd,fun χ => ?_⟩
  obtain ⟨P,hP,hU,h⟩ := H χ
  refine ⟨P,hP,hU,fun f g hf hg hu hv => h f g hf hg ?_⟩
  apply hU.reflect (hm.trans hn) ⟨0,hm⟩
  exact funext fun a => Nat.mul_left_cancel hk ((hu.size a).trans (hv.size a).symm)

/-- Rational profiles in common-denominator form: the mass of label i
is w i / D. No choice of reduced fractions is required. -/
def HasProfile {k n : ℕ} (u : Word (Fin k) n) (D : ℕ) (w : Fin k → ℕ) : Prop :=
  ∀ i, D * content u i = n * w i

/-- The two-profile consequence of Theorem 3. We use m copies of each
unit of the denominator so the merging map can start with the identity. -/
theorem twoProfiles {k m D : ℕ} (hk : 0 < k)
    (hkm : k ≤ m) (ρ : Fin k → ℕ) (σ : Fin m → ℕ) (hs : ∀ i, 0 < σ i)
    (ht : ∑ i, σ i = D) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, m < n ∧ D ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ E : Word (Fin m) n, Rigid E ∧ HasProfile E D σ ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          HasProfile (f ∘ E) D ρ → HasProfile (g ∘ E) D ρ →
          χ (f ∘ E) = χ (g ∘ E) := by
  classical
  have hm := hk.trans_le hkm
  have hD : 0 < D := (hs ⟨0,hm⟩).trans_le
    ((Finset.single_le_sum (f:=σ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans_eq ht)
  have hmd : m ≤ m * D := by simpa using Nat.mul_le_mul_left m hD
  obtain ⟨u,hu,hsz⟩ := exists_prefix_counts (m:=m*D) (id : Fin m → Fin m)
    (fun i => m * σ i) (fun i => by simpa using Nat.mul_le_mul_left m (hs i))
    (by rw [← Finset.mul_sum, ht]) hmd
  have hru : Rigid u := by
    apply rigid_prefix hmd
    have hh : u ∘ Fin.castLE hmd = id := funext hu
    rw [hh]
    exact ⟨Function.surjective_id, fun i j h x e => ⟨i,by change x = j at e; subst x; exact h,rfl⟩⟩
  obtain ⟨n,hn,hd,H⟩ := profiles k (m*D) hk (hkm.trans hmd) C
  refine ⟨n,hmd.trans_lt hn,dvd_trans (dvd_mul_left D m) hd,fun χ => ?_⟩
  obtain ⟨P,hP,hU,h⟩ := H χ
  let i : Fin (m*D) := ⟨0,hm.trans_le hmd⟩
  refine ⟨u ∘ P,hru.comp hP,?_,?_⟩
  · intro j
    rw [hU.scale i, hsz]
    change D * (content P i * (m * σ j)) = _
    calc
      _ = (m*D*content P i)*σ j := by ring
      _ = _ := by rw [hU.size]
  intro f g hf hg h₁ h₂
  apply h (f ∘ u) (g ∘ u) (hf.comp hru) (hg.comp hru)
  apply hU.reflect ((hm.trans_le hmd).trans hn) i
  exact funext fun a => Nat.mul_left_cancel hD ((h₁ a).trans (h₂ a).symm)

/-- A class map constant on the fibres of another is obtained by a rigid
merger. Thus the statements above cover *all* coarsenings. -/
theorem Rigid.factor {n D k : ℕ} {P : Word (Fin D) n} {F : Word (Fin k) n}
    (hP : Rigid P) (hF : Rigid F) (h : ∀ i j, P i = P j → F i = F j) :
    ∃ f : Fin D → Fin k, Rigid f ∧ F = f ∘ P := by
  classical
  obtain ⟨s,hs⟩ := hP.1.hasRightInverse
  let f := F ∘ s
  have he (i : Fin n) : F i = f (P i) := h _ _ (hs _).symm
  refine ⟨f,⟨?_,?_⟩,funext he⟩
  · intro j
    obtain ⟨x,hx⟩ := hF.1 j
    exact ⟨P x,(he x).symm.trans hx⟩
  intro i j hij a ha
  let S := Finset.univ.filter (fun x => P x = a)
  have non : S.Nonempty := ⟨s a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs a⟩⟩
  let x := S.min' non
  have hx : P x = a := (Finset.mem_filter.mp (S.min'_mem non)).2
  obtain ⟨y,hy,hi⟩ := hF.2 i j hij x (by rw [he,hx,ha])
  refine ⟨P y,?_,(he y).symm.trans hi⟩
  by_contra! hle
  have low : ∀ z, P z = a → x ≤ z := fun z hz =>
    S.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  rcases hle.eq_or_lt with heq|hlt
  · exact hy.not_ge (low y heq.symm)
  obtain ⟨z,hz,hza⟩ := hP.2 a (P y) hlt y rfl
  exact (hz.trans hy).not_ge (low z hza)

/-- Direct class-map formulation, without specifying the merger. -/
theorem profileCoarsenings (k D : ℕ) (hk : 0 < k)
    (hle : k ≤ D) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, D < n ∧ D ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin D) n, Rigid P ∧ Uniform P ∧
        ∀ F G : Word (Fin k) n, Rigid F → Rigid G →
          (∀ i j, P i = P j → F i = F j) → (∀ i j, P i = P j → G i = G j) →
          content F = content G → χ F = χ G := by
  obtain ⟨n,hn,hd,H⟩ := profiles k D hk hle C
  refine ⟨n,hn,hd,fun χ => ?_⟩
  obtain ⟨P,hP,hU,h⟩ := H χ
  refine ⟨P,hP,hU,fun F G hF hG hf hg e => ?_⟩
  obtain ⟨f,rf,rfl⟩ := hP.factor hF hf
  obtain ⟨g,rg,rfl⟩ := hP.factor hG hg
  exact h f g rf rg (hU.reflect ((hk.trans_le hle).trans hn) ⟨0,hk.trans_le hle⟩ e)

end Equipartitions
