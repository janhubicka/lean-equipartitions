module

public import Equipartitions.Profiles

/-! # Weighted Graham–Rothschild, directly by one completion

The target partition need not be uniform. Instead of splitting an
equipartition of a larger number of classes, complete the initial
rigid surjection to the desired integer weights in one step.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions

/-- Content of a merger when each source class has a prescribed weight. -/
noncomputable def weightedContent {m k : ℕ} (σ : Fin m → ℕ) (f : Fin m → Fin k) (a : Fin k) : ℕ :=
  ∑ i, if f i = a then σ i else 0

private theorem weightedContent_le {m k : ℕ} (σ : Fin m → ℕ) (f : Fin m → Fin k) (a : Fin k) :
    weightedContent σ f a ≤ ∑ i, σ i := by
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

private theorem weighted_rigid_prefix {n d D : ℕ} (h : d ≤ n) (v : Fin n → Fin D)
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

/-- Quantitative reduction at specified lengths: a single ordinary dual
Ramsey witness and a single stabilized tail suffice. No new length is chosen. -/
theorem weightedProfiles_at {k s T : ℕ} (hk : 0 < k) (hks : k ≤ s)
    (σ : Fin s → ℕ) (hs : ∀ i, 0 < σ i) (hTsum : ∑ i, σ i = T)
    (C : Type) [Fintype C] [Nonempty C]
    {d n : ℕ} (hT : 1 < T) (hd : s ≤ d) (hn : d < n)
    (H : ∀ χ : Word (Fin k) d → ((Fin k → Fin T) → C),
      ∃ E : Word (Fin s) d, Rigid E ∧
        ∀ f g : Fin s → Fin k, Rigid f → Rigid g → χ (f ∘ E) = χ (g ∘ E))
    (W : ∀ χ : Word (Fin k) n → C,
      ∃ π : Fin n → Fin d ⊕ (Fin d × Fin (T-1)), Uniform π ∧
        (∀ i, π (Fin.castLE hn.le i) = .inl i) ∧
        ∀ (f : Fin d → Fin k), Function.Surjective f →
          ∀ u v : Fin d × Fin (T-1) → Fin k, content u = content v →
            χ (Sum.elim f u ∘ π) = χ (Sum.elim f v ∘ π)) :
    s < n ∧ T ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∀ f g : Fin s → Fin k, Rigid f → Rigid g →
          weightedContent σ f = weightedContent σ g →
          χ (f ∘ P) = χ (g ∘ P) := by
  classical
  let : NeZero d := ⟨(hk.trans_le (hks.trans hd)).ne'⟩
  let B := Fin k → Fin T
  let J := Fin d × Fin (T-1)
  have solve (χ : Word (Fin k) n → C) :
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∃ a₀ : ℕ, 0 < a₀ ∧ n = a₀*T ∧
          ∀ f g : Fin s → Fin k, Rigid f → Rigid g →
            weightedContent σ f = weightedContent σ g → χ (f ∘ P) = χ (g ∘ P) := by
    obtain ⟨π,hπ,hfix,hcol⟩ := W χ
    let fits (x : Fin d → Fin k) (b : B) (u : J → Fin k) :=
      ∀ a, content x a + content u a = d * ((b a).val+1)
    let color (x : Fin d → Fin k) (b : B) :=
      if h : ∃ u, fits x b u then χ (Sum.elim x h.choose ∘ π) else Classical.arbitrary C
    obtain ⟨E,hE,mono⟩ := H color
    -- Weighted completion, with every prefix letter allowed.
    have hlen : d + d*(T-1) = d*T := by rw [add_comm, ← Nat.mul_succ]; congr 1; omega
    have hle : d ≤ d*T := by simpa using Nat.mul_le_mul_left d (show 1 ≤ T by omega)
    obtain ⟨u,hu,huc⟩ := exists_prefix_counts (m:=d*T) E (fun i => d*σ i)
      (fun i => by simpa using Nat.mul_le_mul_left d (hs i))
      (by rw [← Finset.mul_sum,hTsum]) hle
    let e : Fin d ⊕ J ≃ Fin (d*T) :=
      (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr hlen))
    let v := u ∘ e
    have head : v ∘ Sum.inl = E := by
      funext i
      change u (e (.inl i)) = E i
      have he : e (.inl i) = Fin.castLE hle i := by
        apply Fin.ext
        change (finSumFinEquiv (n:=d*(T-1)) (.inl i)).val = i.val
        rw [finSumFinEquiv_apply_left]
        rfl
      rw [he]; exact hu i
    have rows (i : Fin s) : content v i = d*σ i := by
      rw [content_reindex,huc]
    let P := v ∘ π
    have pref : P ∘ Fin.castLE hn.le = E := by
      funext i
      change v (π _) = _
      rw [hfix]; exact congrFun head i
    let a₀ := content π (.inl 0) * d
    have htotal : n = a₀*T := by
      have eq := content_total π
      simp only [hπ _ (.inl 0), Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_sum, Fintype.card_fin] at eq
      simp only [Fintype.card_prod,Fintype.card_fin] at eq
      change (d+d*(T-1))*content π (.inl 0) = n at eq
      rw [hlen] at eq
      dsimp [a₀]
      nlinarith
    have ha₀ : 0 < a₀ := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_mul] at htotal
      omega
    have hprofile (i : Fin s) : content P i = a₀ * σ i := by
      change content (v ∘ π) i = _
      rw [hπ.scale (.inl 0),rows]
      simp only [a₀,mul_assoc]
    refine ⟨P,weighted_rigid_prefix hn.le P (by rw [pref]; exact hE),?_,a₀,ha₀,htotal,?_⟩
    · intro i
      rw [hprofile,htotal]
      ring
    intro f g hf hg he
    have hwpos (a : Fin k) : 0 < weightedContent σ f a := by
      obtain ⟨i,hi⟩ := hf.1 a
      unfold weightedContent
      exact (hs i).trans_le (by
        simpa [hi] using Finset.single_le_sum (f := fun j => if f j = a then σ j else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    let b : B := fun a => ⟨weightedContent σ f a - 1, by
      have hh := (weightedContent_le σ f a).trans_eq hTsum
      have hp := hwpos a
      omega⟩
    have hb (a : Fin k) : (b a).val + 1 = weightedContent σ f a :=
      Nat.sub_add_cancel (hwpos a)
    have size (f : Fin s → Fin k) (a : Fin k) :
        content (f ∘ v) a = d * weightedContent σ f a := by
      rw [content_comp,weightedContent,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [rows]
      split <;> simp_all
    have key (p : Fin s → Fin k) (hp : Rigid p)
        (eq : weightedContent σ f = weightedContent σ p) :
        color (p ∘ E) b = χ (p ∘ P) := by
      let tail := (p ∘ v) ∘ Sum.inr
      have hh : (p ∘ v) ∘ Sum.inl = p ∘ E := congrArg (p ∘ ·) head
      have hu : fits (p ∘ E) b tail := by
        intro a
        rw [hb,← hh]
        change count (fun i => (p ∘ v) (Sum.inl i) = a) + count (fun j => (p ∘ v) (Sum.inr j) = a) = _
        rw [← count.sum (fun i => (p ∘ v) i = a)]
        change content (p ∘ v) a = _
        rw [size,eq]
      have hex : ∃ y, fits (p ∘ E) b y := ⟨tail,hu⟩
      unfold color
      rw [dite_eq_left hex]
      have same : content hex.choose = content tail :=
        funext fun a => Nat.add_left_cancel ((hex.choose_spec a).trans (hu a).symm)
      rw [hcol _ (hp.1.comp hE.1) _ _ same]
      have hsum : Sum.elim (p ∘ E) tail = p ∘ v := by
        funext i
        cases i with
        | inl i => exact (congrFun hh i).symm
        | inr i => rfl
      rw [hsum]; rfl
    exact (key f hf rfl).symm.trans ((congrFun (mono f g hf hg) b).trans (key g hg he))
  obtain ⟨_,_,_,a₀,_,hN,_⟩ := solve (fun _ => Classical.arbitrary C)
  refine ⟨hd.trans_lt hn,⟨a₀,by rw [hN,mul_comm]⟩,fun χ => ?_⟩
  obtain ⟨P,hP,hpr,_,_,_,H'⟩ := solve χ
  exact ⟨P,hP,hpr,H'⟩

/-- Simultaneous prescribed profiles, by direct weighted completion.
All rigid mergers with equal weighted content have the same color. -/
theorem weightedProfiles {k s T : ℕ} (hk : 0 < k) (hks : k ≤ s)
    (σ : Fin s → ℕ) (hs : ∀ i, 0 < σ i) (hTsum : ∑ i, σ i = T)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, s < n ∧ T ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∀ f g : Fin s → Fin k, Rigid f → Rigid g →
          weightedContent σ f = weightedContent σ g →
          χ (f ∘ P) = χ (g ∘ P) := by
  classical
  have hS : 0 < s := hk.trans_le hks
  have hsT : s ≤ T := by
    calc
      s = ∑ _i : Fin s, (1 : ℕ) := by simp
      _ ≤ ∑ i, σ i := Finset.sum_le_sum fun i _ => hs i
      _ = T := hTsum
  by_cases h : T = 1
  · have Hs : s = 1 := by omega
    have Hk : k = 1 := by omega
    rw [h] at hTsum ⊢
    subst s; subst k
    refine ⟨2,by decide,one_dvd _,fun _ => ⟨fun _ => 0,⟨?_,?_⟩,?_,?_⟩⟩
    · exact fun a => ⟨0,Subsingleton.elim _ _⟩
    · intro i j h; exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ h)).elim
    · intro i
      have hh : σ i = 1 := by simpa [Subsingleton.elim i 0] using hTsum
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [hh,content,count]
    · intro f g _ _ _; rw [show f = g from funext fun i => Subsingleton.elim _ _]
  let : Nonempty (Fin T) := ⟨⟨0,by omega⟩⟩
  let B := Fin k → Fin T
  obtain ⟨d,hd,H⟩ := finiteDualRamsey k s hk hks (B → C)
  have dp := hS.trans_le hd
  let : NeZero d := ⟨dp.ne'⟩
  let J := Fin d × Fin (T-1)
  let : Nonempty J := ⟨(0,⟨0,by omega⟩)⟩
  obtain ⟨n,hn,W⟩ := partite d J (Fin k) C
  obtain ⟨hN,hdiv,H'⟩ := weightedProfiles_at hk hks σ hs hTsum C (by omega) hd hn H W
  exact ⟨n,hN,hdiv,H'⟩

/-- Actual coarsening sizes are the weighted merger contents times
the length and divided by the common denominator. -/
theorem HasProfile.merger {k s T n : ℕ} {σ : Fin s → ℕ} {P : Word (Fin s) n}
    (hP : HasProfile P T σ) (f : Fin s → Fin k) (a : Fin k) :
    T * content (f ∘ P) a = n * weightedContent σ f a := by
  classical
  rw [content_comp,weightedContent,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all [hP i]

/-- Simultaneous all output profiles in the language of actual class sizes. -/
theorem weightedProfileCoarsenings {k s T : ℕ} (hk : 0 < k) (hks : k ≤ s)
    (σ : Fin s → ℕ) (hs : ∀ i, 0 < σ i) (hTsum : ∑ i, σ i = T)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, s < n ∧ T ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∀ F G : Word (Fin k) n, Rigid F → Rigid G →
          (∀ i j, P i = P j → F i = F j) → (∀ i j, P i = P j → G i = G j) →
          content F = content G → χ F = χ G := by
  obtain ⟨n,hn,hd,H⟩ := weightedProfiles hk hks σ hs hTsum C
  refine ⟨n,hn,hd,fun χ => ?_⟩
  obtain ⟨P,hP,hpr,h⟩ := H χ
  refine ⟨P,hP,hpr,fun F G hF hG hf hg e => ?_⟩
  obtain ⟨f,rf,rfl⟩ := hP.factor hF hf
  obtain ⟨g,rg,rfl⟩ := hP.factor hG hg
  apply h f g rf rg
  funext a
  apply Nat.mul_left_cancel (show 0 < n by omega)
  rw [← hpr.merger,← hpr.merger,e]

/-- Finite fusion across all dimensions up to K. One weighted completion
followed by uniform embeddings preserves the specified output weights.
The colors of *all* coarsenings simultaneously depend only on their
dimension and weighted content. -/
theorem weightedFusion {s T : ℕ} (hS : 0 < s) (σ : Fin s → ℕ)
    (hs : ∀ i, 0 < σ i) (hTsum : ∑ i, σ i = T)
    (C : Type) [Fintype C] [Nonempty C] :
    ∀ K : ℕ, K ≤ s →
      ∃ n : ℕ, s < n ∧ T ∣ n ∧
        ∀ χ : (k : ℕ) → Word (Fin k) n → C,
          ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
            ∀ k : ℕ, 0 < k → k ≤ K → ∀ f g : Fin s → Fin k,
              Rigid f → Rigid g → weightedContent σ f = weightedContent σ g →
                χ k (f ∘ P) = χ k (g ∘ P) := by
  classical
  have hT : 0 < T := (hs ⟨0,hS⟩).trans_le
    ((Finset.single_le_sum (f:=σ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans_eq hTsum)
  intro K
  induction K with
  | zero =>
    intro _
    obtain ⟨n,hn,hd,H⟩ := weightedProfiles (k:=1) (by decide) hS σ hs hTsum C
    refine ⟨n,hn,hd,fun χ => ?_⟩
    obtain ⟨P,hP,hpr,_⟩ := H (χ 1)
    exact ⟨P,hP,hpr,fun k hk hle => by omega⟩
  | succ K ih =>
    intro hK
    obtain ⟨d,hd,hdiv,H⟩ := ih (by omega)
    obtain ⟨n,hn,hnd,W⟩ := profiles (K+1) d (by omega) (by omega) C
    refine ⟨n,hd.trans hn,dvd_trans hdiv hnd,fun χ => ?_⟩
    obtain ⟨U,hU,hUnif,mono⟩ := W (χ (K+1))
    obtain ⟨P,hP,hpr,prev⟩ := H (fun k f => χ k (f ∘ U))
    let i : Fin d := ⟨0,by omega⟩
    refine ⟨P ∘ U,hP.comp hU,?_,?_⟩
    · intro a
      rw [hUnif.scale i]
      calc
        T * (content U i * content P a) = content U i * (T * content P a) := by ring
        _ = content U i * (d * σ a) := by rw [hpr a]
        _ = (d * content U i) * σ a := by ring
        _ = n * σ a := by rw [hUnif.size]
    intro k hk hle f g hf hg he
    by_cases h : k ≤ K
    · exact prev k hk h f g hf hg he
    · have hEq : k = K+1 := by omega
      subst k
      apply mono (f ∘ P) (g ∘ P) (hf.comp hP) (hg.comp hP)
      funext a
      apply Nat.mul_left_cancel hT
      rw [hpr.merger,hpr.merger,he]

/-- Ordinary dual Ramsey fusion, before any frequency constraints are
imposed. Colorings for all arities up to K are treated in reverse order. -/
theorem finiteDualFusion (s : ℕ) (C : Type) [Fintype C] [Nonempty C] :
    ∀ K : ℕ, K ≤ s → ∃ d : ℕ, s ≤ d ∧
      ∀ χ : (k : ℕ) → Word (Fin k) d → C,
        ∃ E : Word (Fin s) d, Rigid E ∧
          ∀ k : ℕ, 0 < k → k ≤ K → ∀ f g : Fin s → Fin k,
            Rigid f → Rigid g → χ k (f ∘ E) = χ k (g ∘ E) := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨s,le_rfl,fun _ => ⟨id,⟨Function.surjective_id,?_⟩,?_⟩⟩
    · intro i j h x e
      exact ⟨i,by change x = j at e; subst x; exact h,rfl⟩
    · intro k hk hle
      omega
  | succ K ih =>
    intro hK
    obtain ⟨d,hd,H⟩ := ih (by omega)
    obtain ⟨n,hn,W⟩ := finiteDualRamsey (K+1) d (by omega) (by omega) C
    refine ⟨n,hd.trans hn,fun χ => ?_⟩
    obtain ⟨U,hU,mono⟩ := W (χ (K+1))
    obtain ⟨E,hE,prev⟩ := H (fun k f => χ k (f ∘ U))
    refine ⟨E ∘ U,hE.comp hU,fun k hk hle f g hf hg => ?_⟩
    by_cases h : k ≤ K
    · exact prev k hk h f g hf hg
    · have hEq : k = K+1 := by omega
      subst k
      exact mono (f ∘ E) (g ∘ E) (hf.comp hE) (hg.comp hE)

/-- The manuscript's weighted parameter-word theorem. First apply ordinary
dual fusion to choose the prefix length, then use a single tail stabilization.
A common list b and rigid class maps express the first-occurrence invariant. -/
theorem weightedWords {s T : ℕ} (hS : 0 < s) (σ : Fin s → ℕ)
    (hs : ∀ i, 0 < σ i) (hTsum : ∑ i, σ i = T)
    (A C : Type) [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] :
    ∃ n : ℕ, s < n ∧ T ∣ n ∧ ∀ χ : Word A n → C,
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∀ k : ℕ, 0 < k → k ≤ s → ∀ (b : Fin k → A) (f g : Fin s → Fin k),
          Rigid f → Rigid g → weightedContent σ f = weightedContent σ g →
            χ (b ∘ f ∘ P) = χ (b ∘ g ∘ P) := by
  classical
  have hsT : s ≤ T := by
    calc
      s = ∑ _i : Fin s, (1 : ℕ) := by simp
      _ ≤ ∑ i, σ i := Finset.sum_le_sum fun i _ => hs i
      _ = T := hTsum
  by_cases h : T = 1
  · have Hs : s = 1 := by omega
    rw [h] at hTsum ⊢
    subst s
    refine ⟨2,by decide,one_dvd _,fun _ => ⟨fun _ => 0,⟨?_,?_⟩,?_,?_⟩⟩
    · exact fun a => ⟨0,Subsingleton.elim _ _⟩
    · intro i j h; exact (lt_irrefl _ ((Subsingleton.elim i j) ▸ h)).elim
    · intro i
      have hh : σ i = 1 := by simpa [Subsingleton.elim i 0] using hTsum
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [hh,content,count]
    · intro k hk hks b f g _ _ _
      have he : k = 1 := by omega
      subst k
      rw [show f = g from funext fun _ => Subsingleton.elim _ _]
  let B := Word A s × (Fin s → Fin (T+1))
  obtain ⟨d,hd,H⟩ := finiteDualFusion s (B → C) s le_rfl
  have dp := hS.trans_le hd
  let : NeZero d := ⟨dp.ne'⟩
  let J := Fin d × Fin (T-1)
  let : Nonempty J := ⟨(0,⟨0,by omega⟩)⟩
  obtain ⟨n,hn,W⟩ := tailStabilization d J A C
  have solve (χ : Word A n → C) :
      ∃ P : Word (Fin s) n, Rigid P ∧ HasProfile P T σ ∧
        ∃ a₀ : ℕ, 0 < a₀ ∧ n = a₀*T ∧
          ∀ k : ℕ, 0 < k → k ≤ s → ∀ (b : Fin k → A) (f g : Fin s → Fin k),
            Rigid f → Rigid g → weightedContent σ f = weightedContent σ g →
              χ (b ∘ f ∘ P) = χ (b ∘ g ∘ P) := by
    obtain ⟨π,hπ,hfix,hcol⟩ := W χ
    let fits {k : ℕ} (x : Fin d → Fin k) (m : Fin k → Fin (T+1)) (u : J → Fin k) :=
      ∀ a, content x a + content u a = d * (m a).val
    let color (k : ℕ) (x : Fin d → Fin k) (b : B) : C :=
      if h : k ≤ s then
        if h' : ∃ u, fits x (b.2 ∘ Fin.castLE h) u then
          χ (b.1 ∘ Fin.castLE h ∘ Sum.elim x h'.choose ∘ π)
        else Classical.arbitrary C
      else Classical.arbitrary C
    obtain ⟨E,hE,mono⟩ := H color
    -- Weighted completion, with every prefix letter allowed.
    have hlen : d + d*(T-1) = d*T := by rw [add_comm, ← Nat.mul_succ]; congr 1; omega
    have hle : d ≤ d*T := by simpa using Nat.mul_le_mul_left d (show 1 ≤ T by omega)
    obtain ⟨u,hu,huc⟩ := exists_prefix_counts (m:=d*T) E (fun i => d*σ i)
      (fun i => by simpa using Nat.mul_le_mul_left d (hs i))
      (by rw [← Finset.mul_sum,hTsum]) hle
    let e : Fin d ⊕ J ≃ Fin (d*T) :=
      (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr hlen))
    let v := u ∘ e
    have head : v ∘ Sum.inl = E := by
      funext i
      change u (e (.inl i)) = E i
      have he : e (.inl i) = Fin.castLE hle i := by
        apply Fin.ext
        change (finSumFinEquiv (n:=d*(T-1)) (.inl i)).val = i.val
        rw [finSumFinEquiv_apply_left]
        rfl
      rw [he]; exact hu i
    have rows (i : Fin s) : content v i = d*σ i := by
      rw [content_reindex,huc]
    let P := v ∘ π
    have pref : P ∘ Fin.castLE hn.le = E := by
      funext i
      change v (π _) = _
      rw [hfix]; exact congrFun head i
    let a₀ := content π (.inl 0) * d
    have htotal : n = a₀*T := by
      have eq := content_total π
      simp only [hπ _ (.inl 0), Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_sum, Fintype.card_fin] at eq
      simp only [J,Fintype.card_prod,Fintype.card_fin] at eq
      change (d+d*(T-1))*content π (.inl 0) = n at eq
      rw [hlen] at eq
      dsimp [a₀]
      nlinarith
    have ha₀ : 0 < a₀ := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,zero_mul] at htotal
      omega
    have hprofile (i : Fin s) : content P i = a₀ * σ i := by
      change content (v ∘ π) i = _
      rw [hπ.scale (.inl 0),rows]
      simp only [a₀,mul_assoc]
    refine ⟨P,weighted_rigid_prefix hn.le P (by rw [pref]; exact hE),?_,a₀,ha₀,htotal,?_⟩
    · intro i
      rw [hprofile,htotal]
      ring
    intro k hk hks b f g hf hg he
    let B₀ (i : Fin s) : A := if h : i.val < k then b ⟨i.val,h⟩ else Classical.arbitrary A
    have hb : B₀ ∘ Fin.castLE hks = b := by
      funext i
      simp [B₀,i.isLt]
    let m : Fin k → Fin (T+1) := fun a => ⟨weightedContent σ f a,
      Nat.lt_succ_of_le ((weightedContent_le σ f a).trans_eq hTsum)⟩
    let M (i : Fin s) : Fin (T+1) := if h : i.val < k then m ⟨i.val,h⟩ else 0
    have hm : M ∘ Fin.castLE hks = m := by
      funext i
      simp [M,i.isLt]
    have size (f : Fin s → Fin k) (a : Fin k) :
        content (f ∘ v) a = d * weightedContent σ f a := by
      rw [content_comp,weightedContent,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [rows]
      split <;> simp_all
    have key (p : Fin s → Fin k) (hp : Rigid p)
        (eq : weightedContent σ f = weightedContent σ p) :
        color k (p ∘ E) (B₀,M) = χ (b ∘ p ∘ P) := by
      let tail := (p ∘ v) ∘ Sum.inr
      have hh : (p ∘ v) ∘ Sum.inl = p ∘ E := congrArg (p ∘ ·) head
      have hu : fits (p ∘ E) m tail := by
        intro a
        change _ = d * weightedContent σ f a
        rw [← hh]
        change count (fun i => (p ∘ v) (Sum.inl i) = a) + count (fun j => (p ∘ v) (Sum.inr j) = a) = _
        rw [← count.sum (fun i => (p ∘ v) i = a)]
        change content (p ∘ v) a = _
        rw [size,eq]
      have hex : ∃ y, fits (p ∘ E) m y := ⟨tail,hu⟩
      unfold color
      rw [dite_eq_left hks]
      change (if h : ∃ u, fits (p ∘ E) (M ∘ Fin.castLE hks) u then
          χ ((B₀ ∘ Fin.castLE hks) ∘ Sum.elim (p ∘ E) h.choose ∘ π)
        else Classical.arbitrary C) = _
      rw [hm,hb,dite_eq_left hex]
      have same : content hex.choose = content tail :=
        funext fun a => Nat.add_left_cancel ((hex.choose_spec a).trans (hu a).symm)
      have same' : content (b ∘ hex.choose) = content (b ∘ tail) := by
        funext a
        rw [content_comp,content_comp,same]
      have surj := hp.1.comp hE.1
      have hLift (u : J → Fin k) (j : J) : ∃ i, (b ∘ p ∘ E) i = (b ∘ u) j := by
        obtain ⟨i,hi⟩ := surj (u j)
        exact ⟨i,congrArg b hi⟩
      have hcol' := hcol (b ∘ p ∘ E) (b ∘ hex.choose) (b ∘ tail)
        (hLift hex.choose) (hLift tail) same'
      have hl (u : J → Fin k) :
          b ∘ Sum.elim (p ∘ E) u = Sum.elim (b ∘ p ∘ E) (b ∘ u) := by
        funext i; cases i <;> rfl
      rw [← Function.comp_assoc, hl, hcol', ← hl]
      have hsum : Sum.elim (p ∘ E) tail = p ∘ v := by
        funext i
        cases i with
        | inl i => exact (congrFun hh i).symm
        | inr i => rfl
      rw [hsum]; rfl
    exact (key f hf rfl).symm.trans ((congrFun (mono k hk hks f g hf hg) (B₀,M)).trans (key g hg he))
  obtain ⟨_,_,_,a₀,_,hN,_⟩ := solve (fun _ => Classical.arbitrary C)
  refine ⟨n,hd.trans_lt hn,⟨a₀,by rw [hN,mul_comm]⟩,fun χ => ?_⟩
  obtain ⟨P,hP,hpr,_,_,_,H'⟩ := solve χ
  exact ⟨P,hP,hpr,H'⟩

/-- Theorem 2's stronger all-profile form, obtained directly from the
weighted completion theorem by setting each output weight equal to one. -/
theorem profileCoarsenings_via_weighted (k D : ℕ) (hk : 0 < k)
    (hle : k ≤ D) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, D < n ∧ D ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin D) n, Rigid P ∧ Uniform P ∧
        ∀ F G : Word (Fin k) n, Rigid F → Rigid G →
          (∀ i j, P i = P j → F i = F j) → (∀ i j, P i = P j → G i = G j) →
          content F = content G → χ F = χ G := by
  obtain ⟨n,hn,hd,H⟩ := weightedProfileCoarsenings hk hle (T:=D)
    (fun _ => 1) (fun _ => by decide) (by simp) C
  refine ⟨n,hn,hd,fun χ => ?_⟩
  obtain ⟨P,hP,hpr,h⟩ := H χ
  refine ⟨P,hP,fun a b => ?_,h⟩
  apply Nat.mul_left_cancel (hk.trans_le hle)
  exact (hpr a).trans (hpr b).symm

/-- The homogeneous dual Ramsey theorem as a consequence of weighted
completion (the proof in the new manuscript). -/
theorem homogeneous_via_weighted (k m : ℕ) (hk : 0 < k)
    (hm : 0 < m) (hkm : k ∣ m) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, m < n ∧ m ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ P : Word (Fin m) n, Rigid P ∧ Uniform P ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          Uniform (f ∘ P) → Uniform (g ∘ P) → χ (f ∘ P) = χ (g ∘ P) := by
  obtain ⟨n,hn,hd,H⟩ := profileCoarsenings_via_weighted k m hk (Nat.le_of_dvd hm hkm) C
  refine ⟨n,hn,hd,fun χ => ?_⟩
  obtain ⟨P,hP,hU,h⟩ := H χ
  refine ⟨P,hP,hU,fun f g hf hg hu hv => ?_⟩
  apply h _ _ (hf.comp hP) (hg.comp hP)
    (fun i j e => congrArg f e) (fun i j e => congrArg g e)
  exact funext fun a => Nat.mul_left_cancel hk ((hu.size a).trans (hv.size a).symm)

/-- Two rational profiles are a direct special case of weighted completion. -/
theorem twoProfiles_via_weighted {k m D : ℕ} (hk : 0 < k)
    (hkm : k ≤ m) (ρ : Fin k → ℕ) (σ : Fin m → ℕ) (hs : ∀ i, 0 < σ i)
    (ht : ∑ i, σ i = D) (C : Type) [Fintype C] [Nonempty C] :
    ∃ n : ℕ, m < n ∧ D ∣ n ∧ ∀ χ : Word (Fin k) n → C,
      ∃ E : Word (Fin m) n, Rigid E ∧ HasProfile E D σ ∧
        ∀ f g : Fin m → Fin k, Rigid f → Rigid g →
          HasProfile (f ∘ E) D ρ → HasProfile (g ∘ E) D ρ →
          χ (f ∘ E) = χ (g ∘ E) := by
  obtain ⟨n,hn,hd,H⟩ := weightedProfiles hk hkm σ hs ht C
  refine ⟨n,hn,hd,fun χ => ?_⟩
  obtain ⟨P,hP,hpr,h⟩ := H χ
  refine ⟨P,hP,hpr,fun f g hf hg hu hv => h f g hf hg ?_⟩
  funext a
  apply Nat.mul_left_cancel (show 0 < n by omega)
  rw [← hpr.merger, ← hpr.merger,hu a,hv a]

end Equipartitions
