module

public import Equipartitions.Dual

/-! # The homogeneous dual Ramsey theorem

The direct partite construction of the arXiv manuscript. Class maps
are numbered by first occurrence, and coarsening is composition.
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

theorem Uniform.size {n k : ℕ} {u : Word (Fin k) n} (hu : Uniform u) (i : Fin k) :
    k * content u i = n := by
  simpa only [hu _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using content_total u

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


/-- Theorem 2: the ordinary dual Ramsey theorem followed by one application
of the partite lemma. No weighted profiles or fusion theorem are used. -/
theorem homogeneous (k m : ℕ) (hk : 0 < k)
    (hm : 0 < m) (hkm : k ∣ m) (C : Type) [Fintype C] [Nonempty C] :
    ∃ N : ℕ, m < N ∧ m ∣ N ∧ ∀ χ : Word (Fin k) N → C,
      ∃ P : Word (Fin m) N, Rigid P ∧ Uniform P ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          Uniform (f ∘ P) → Uniform (g ∘ P) → χ (f ∘ P) = χ (g ∘ P) := by
  classical
  have hle := Nat.le_of_dvd hm hkm
  by_cases h : m = 1
  · subst m
    have H : k = 1 := by omega
    subst k
    refine ⟨2, by decide, one_dvd _, fun _ => ⟨fun _ => 0, ⟨?_,?_⟩, ?_, ?_⟩⟩
    · exact fun a => ⟨0, Subsingleton.elim _ _⟩
    · intro i j h; exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ h)).elim
    · intro i j; rw [Subsingleton.elim i j]
    · intro f g _ _ _ _; rw [Subsingleton.elim f g]
  obtain ⟨d,hd,H⟩ := finiteDualRamsey k m hk hle C
  have dp : 0 < d := hm.trans_le hd
  have d2 : 2 ≤ d := by omega
  have hdn : d ≤ d*m := by nlinarith
  obtain ⟨N,hN,hdvd,W⟩ := partiteFin dp hdn (Fin k) C
  have hnN : d*m ≤ N := by
    obtain ⟨q,hq⟩ := hdvd
    have qp : 0 < q := by
      by_contra! hz
      have : q = 0 := by omega
      simp [this] at hq
      omega
    nlinarith
  have hmN : m < N := by nlinarith
  refine ⟨N,hmN,dvd_trans (dvd_mul_left m d) hdvd,fun χ => ?_⟩
  obtain ⟨π,hπ,hsπ,hfix,hcol⟩ := W χ
  obtain ⟨r,hr⟩ := hkm
  have rp : 0 < r := by
    by_contra! hz
    have : r = 0 := by omega
    simp [this] at hr
    omega
  have hcount : k * (d*r) = d*m := by rw [hr]; ring
  have extend (x : Word (Fin k) d) :
      ∃ u : Word (Fin k) (d*m), u ∘ Fin.castLE hdn = x ∧
        ∀ a, content u a = d*r := by
    obtain ⟨u,hu,hc⟩ := exists_prefix_counts x (fun _ => d*r)
      (fun _ => by nlinarith) (by simpa using hcount) hdn
    exact ⟨u,funext hu,fun a => congrFun hc a⟩
  let color (x : Word (Fin k) d) := χ ((extend x).choose ∘ π)
  obtain ⟨E,hE,mono⟩ := H color
  obtain ⟨v,hv,hvcount⟩ := exists_prefix_counts E (fun _ => d)
    (fun _ => le_rfl) (by simp [Nat.mul_comm]) hdn
  let P := v ∘ π
  have pref : P ∘ Fin.castLE hN = E := by
    funext i
    change v (π _) = _
    rw [hfix, hv]
  have bal : Uniform v := fun a b => (congrFun hvcount a).trans (congrFun hvcount b).symm
  have hP : Uniform P := by
    intro a b
    unfold P
    rw [hπ.scale ⟨0,by positivity⟩,hπ.scale ⟨0,by positivity⟩, bal a b]
  refine ⟨P,rigid_prefix hN P (by rw [pref]; exact hE),hP,?_⟩
  have key (f : Fin m → Fin k) (hf : Rigid f) (hu : Uniform (f ∘ P)) :
      color (f ∘ E) = χ (f ∘ P) := by
    have hvU : Uniform (f ∘ v) := by
      intro a b
      have hp := hu a b
      change content ((f ∘ v) ∘ π) a = content ((f ∘ v) ∘ π) b at hp
      let i : Fin (d*m) := ⟨0,by positivity⟩
      have pp : 0 < content π i := by
        obtain ⟨j,hj⟩ := hsπ i
        let : Nonempty {j // π j = i} := ⟨⟨j,hj⟩⟩
        exact Nat.card_pos
      rw [hπ.scale i,hπ.scale i] at hp
      exact Nat.mul_left_cancel pp hp
    have vc (a : Fin k) : content (f ∘ v) a = d*r :=
      Nat.mul_left_cancel hk ((hvU.size a).trans hcount.symm)
    have hcont : content (extend (f ∘ E)).choose = content (f ∘ v) :=
      funext fun a => ((extend (f ∘ E)).choose_spec.2 a).trans (vc a).symm
    have hhead : (extend (f ∘ E)).choose ∘ Fin.castLE hdn =
        (f ∘ v) ∘ Fin.castLE hdn := by
      rw [(extend (f ∘ E)).choose_spec.1]
      funext i
      exact (congrArg f (hv i)).symm
    have hsurj : Function.Surjective ((extend (f ∘ E)).choose ∘ Fin.castLE hdn) := by
      rw [(extend (f ∘ E)).choose_spec.1]
      exact hf.1.comp hE.1
    exact hcol _ _ hcont hhead hsurj
  intro f g hf hg hu hgU
  exact (key f hf hu).symm.trans ((mono f g hf hg).trans (key g hg hgU))

/-- Equivalent formulation quantifying over all rigid coarsenings. -/
theorem homogeneousCoarsenings (k m : ℕ) (hk : 0 < k)
    (hm : 0 < m) (hkm : k ∣ m) (C : Type) [Fintype C] [Nonempty C] :
    ∃ N : ℕ, m < N ∧ m ∣ N ∧ ∀ χ : Word (Fin k) N → C,
      ∃ P : Word (Fin m) N, Rigid P ∧ Uniform P ∧
        ∀ F G : Word (Fin k) N, Rigid F → Rigid G →
          (∀ i j, P i = P j → F i = F j) →
          (∀ i j, P i = P j → G i = G j) →
          Uniform F → Uniform G → χ F = χ G := by
  obtain ⟨N,hn,hd,H⟩ := homogeneous k m hk hm hkm C
  refine ⟨N,hn,hd,fun χ => ?_⟩
  obtain ⟨P,hP,hU,h⟩ := H χ
  refine ⟨P,hP,hU,fun F G hF hG hf hg eF eG => ?_⟩
  obtain ⟨f,rf,rfl⟩ := hP.factor hF hf
  obtain ⟨g,rg,rfl⟩ := hP.factor hG hg
  exact h f g rf rg eF eG

end Equipartitions
