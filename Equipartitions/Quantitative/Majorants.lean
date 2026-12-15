module

public import Equipartitions.Quantitative.Amplification

/-! # Witness majorants

A scalar majorant bounds the common length uniformly in the number of blocks
and the palette size. This form makes primitive recursion through exact tagged
operations transparent.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- Uniform in every smaller number of blocks and colours. The bound is
not required to be a permissible length itself or even to be monotone. -/
def TaggedBound {X A F : Type} (f : F → X → A) (R : Setoid X)
    (ε : ℚ) (B : ℕ → ℕ) : Prop :=
  ∀ s k ℓ : ℕ, k ≤ s → ℓ ≤ s → 0 < ℓ →
    ∃ n : ℕ, 0 < n ∧ n ≤ B s ∧ TaggedAt f R ε (Fin k) (Fin n) (Fin ℓ)

/-- Use the same majorant at arbitrary finite block and palette types. -/
theorem TaggedBound.at {X A F K C : Type} [Fintype K] [Fintype C] [Nonempty C]
    {f : F → X → A} {R : Setoid X} {ε : ℚ} {B : ℕ → ℕ}
    (h : TaggedBound f R ε B) (s : ℕ)
    (hk : Fintype.card K ≤ s) (hc : Fintype.card C ≤ s) :
    ∃ n : ℕ, 0 < n ∧ n ≤ B s ∧ TaggedAt f R ε K (Fin n) C := by
  classical
  obtain ⟨n,hn,hN,H⟩ := h s _ _ hk hc Fintype.card_pos
  exact ⟨n,hn,hN,H.reindex (Fintype.equivFin K) (Equiv.refl _) (Fintype.equivFin C).symm⟩

/-- Pointwise enlargement of the majorant. -/
theorem TaggedBound.mono {X A F : Type}
    {f : F → X → A} {R : Setoid X} {ε : ℚ} {B D : ℕ → ℕ}
    (h : TaggedBound f R ε B) (hle : ∀ s, B s ≤ D s) : TaggedBound f R ε D := by
  intro s k ℓ hk hℓ hp
  obtain ⟨n,hn,hN,H⟩ := h s k ℓ hk hℓ hp
  exact ⟨n,hn,hN.trans (hle s),H⟩

/-- A tagged product majorant obtained by the same rectangular recursion as
the ordinary product lemma, now with alphabet A⊕F and observers Option X. -/
theorem tagged_products_bounded {X A F : Type} [Fintype X] [Fintype A] [Fintype F]
    [Nonempty A] {f : F → X → A} {R : Setoid X} {ε : ℚ}
    (L : ℕ → ℕ) (hmono : Monotone L)
    (base : ∀ ℓ : ℕ, 0 < ℓ → ∃ b : ℕ, 0 < b ∧ b ≤ L ℓ ∧
      ∀ χ : Word A b → Fin ℓ, ∃ w : VariableWord A F b, density w = ε ∧
        ∀ x y, R.r x y → χ (eval f w x) = χ (eval f w y))
    (K P k : ℕ) (hk : k ≤ K) :
    ∀ (C : Type) [Fintype C] [Nonempty C],
    Fintype.card C ^ ((Fintype.card X+1)^k) ≤ P →
    ∃ n : ℕ, 0 < n ∧ n ≤ productBudget L (Fintype.card A+Fintype.card F) K P k ∧
      TaggedAt f R ε (Fin k) (Fin n) C := by
  classical
  induction k with
  | zero =>
    intro C _ _ _
    exact ⟨1,by omega,by simp [productBudget],taggedAt_zero⟩
  | succ k ih =>
    intro C _ _ hP
    have hX : 0 < Fintype.card X+1 := by omega
    have hA : 0 < Fintype.card A+Fintype.card F := by positivity
    have hC : 0 < Fintype.card C := Fintype.card_pos
    have hCP : Fintype.card C ≤ P :=
      (Nat.le_pow (Nat.pow_pos hX)).trans hP
    have hP' : Fintype.card (Option X → C) ^ ((Fintype.card X+1)^k) ≤ P := by
      rw [Fintype.card_fun,Fintype.card_option,← Nat.pow_mul,mul_comm,← pow_succ]
      exact hP
    obtain ⟨a,ha,hab,hprev⟩ := ih (by omega) (Option X → C) hP'
    let D := (Fin k → Fin a → A ⊕ F) → C
    let ℓ := Fintype.card D
    let e := Fintype.equivFin D
    have hℓ : ℓ = Fintype.card C ^ ((Fintype.card A+Fintype.card F)^(k*a)) := by
      simp [ℓ,D,← Nat.pow_mul,mul_comm]
    obtain ⟨b,hb,hbL,H⟩ := base ℓ (by rw [hℓ]; positivity)
    have hlast : TaggedAt f R ε (Fin 1) (Fin b) D := by
      apply taggedAt_one
      intro χ
      obtain ⟨w,hw,H'⟩ := H (e ∘ χ)
      exact ⟨w,hw,fun x y hxy => e.injective (H' x y hxy)⟩
    refine ⟨a*b,Nat.mul_pos ha hb,?_,taggedAt_step k a b ha hb hprev hlast⟩
    let A₀ := productBudget L (Fintype.card A+Fintype.card F) K P k
    have hℓB : ℓ ≤ P ^ ((Fintype.card A+Fintype.card F)^(K*A₀)) := by
      rw [hℓ]
      exact (Nat.pow_le_pow_left hCP _).trans
        (Nat.pow_le_pow_right (hC.trans_le hCP)
          (Nat.pow_le_pow_right hA (Nat.mul_le_mul (by omega : k ≤ K) hab)))
    calc
      a*b ≤ A₀ * L (P ^ ((Fintype.card A+Fintype.card F)^(K*A₀))) :=
        Nat.mul_le_mul hab (hbL.trans (hmono hℓB))
      _ = productBudget L (Fintype.card A+Fintype.card F) K P (k+1) := by
        simp only [productBudget,A₀,Function.iterate_succ_apply']

/-- A single uniform tagged product bound for the binary projection family.
We use the maximum number s of blocks, even when fewer blocks are requested. -/
def binaryTaggedBudget (s : ℕ) : ℕ :=
  productBudget (fun ℓ => 2^(ℓ+1)) 4 s (s^(3^s)) s

theorem binary_tagged_bound :
    TaggedBound binaryFamily (⊤ : Setoid Bool) (1/2) binaryTaggedBudget := by
  intro s k ℓ hk hℓ hp
  let : Nonempty (Fin ℓ) := ⟨⟨0,hp⟩⟩
  have hs : 0 < s := hp.trans_le hℓ
  have hP : Fintype.card (Fin ℓ) ^ ((Fintype.card Bool+1)^k) ≤ s^(3^s) := by
    simp only [Fintype.card_fin,Fintype.card_bool]
    exact (Nat.pow_le_pow_left hℓ _).trans
      (Nat.pow_le_pow_right hs (Nat.pow_le_pow_right (by decide) hk))
  obtain ⟨n,hn,hN,H⟩ := tagged_products_bounded
    (f:=binaryFamily) (R:=(⊤ : Setoid Bool)) (ε:=1/2)
    (fun ℓ => 2^(ℓ+1)) (fun a b hab => Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right hab 1))
    (fun l _ => ⟨2^(l+1),by positivity,le_rfl,fun χ => by
      obtain ⟨w,hw,hc⟩ := binary_at l χ
      exact ⟨w,hw,fun x y _ => hc x y⟩⟩) s (s^(3^s)) k hk (Fin ℓ) hP
  refine ⟨n,hn,hN.trans ?_,H⟩
  simp only [Fintype.card_bool]
  unfold binaryTaggedBudget
  let step (a : ℕ) := a * 2^((s^(3^s))^(4^(s*a))+1)
  have he (j : ℕ) : step^[j] 1 ≤ step^[j+1] 1 := by
    rw [Function.iterate_succ_apply']
    exact Nat.le_mul_of_pos_right _ (by dsimp [step]; positivity)
  have H' : ∀ j, k ≤ j → step^[k] 1 ≤ step^[j] 1 := by
    intro j hj
    induction j with
    | zero => have : k = 0 := by omega
              subst k; rfl
    | succ j ih =>
      by_cases hj' : k ≤ j
      · exact (ih hj').trans (he j)
      · have : k = j+1 := by omega
        subst k; rfl
  exact H' s hk

theorem primrec_binary_tagged_budget : Primrec binaryTaggedBudget := by
  unfold binaryTaggedBudget
  exact (primrec_productBudget primrec_binary_length).comp
    ((Primrec.const 4).pair (Primrec.id.pair
      ((primrec_pow.comp Primrec.id (primrec_pow.comp (Primrec.const 3) Primrec.id)).pair Primrec.id)))

/-- An elementary budget for the vector palette on inner blocks.
It bounds both the number of inner blocks and the number of vector colours. -/
def innerBudget (r s m : ℕ) : ℕ := s*m + s^(r^(s*m))

/-- The palette budget for a tagged extension with at most r observers. -/
def extensionBudget (r s : ℕ) : ℕ := s + s^(r^s)

theorem primrec_innerBudget :
    Primrec (fun p : ℕ × ℕ × ℕ => innerBudget p.1 p.2.1 p.2.2) := by
  unfold innerBudget
  have hp := Primrec.fst.comp Primrec.snd (α := ℕ × ℕ × ℕ)
  have hm := Primrec.nat_mul.comp hp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp hm (primrec_pow.comp hp (primrec_pow.comp Primrec.fst hm))

theorem primrec_extensionBudget :
    Primrec (fun p : ℕ × ℕ => extensionBudget p.1 p.2) :=
  Primrec.nat_add.comp Primrec.snd (primrec_pow.comp Primrec.snd
    (primrec_pow.comp Primrec.fst Primrec.snd))

/-- The inner block and vector palette cardinalities fit innerBudget. -/
theorem innerBudget_cards {K I C D : Type} [Fintype K] [Fintype I] [Fintype C]
    [Fintype D] [DecidableEq K] [DecidableEq I] [DecidableEq D]
    [Nonempty C] [Nonempty D] (r s m : ℕ)
    (hK : Fintype.card K ≤ s) (hI : Fintype.card I ≤ m)
    (hC : Fintype.card C ≤ s) (hD : Fintype.card D ≤ r) :
    Fintype.card (K×I) ≤ innerBudget r s m ∧
    Fintype.card (((K×I) → D) → C) ≤ innerBudget r s m := by
  classical
  have hs : 0 < s := Fintype.card_pos.trans_le hC
  have hr : 0 < r := Fintype.card_pos.trans_le hD
  have hKI : Fintype.card (K×I) ≤ s*m := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul hK hI
  refine ⟨hKI.trans (Nat.le_add_right _ _),?_⟩
  calc
    _ = Fintype.card C ^ (Fintype.card D ^ Fintype.card (K×I)) := by simp
    _ ≤ s^(r^(s*m)) :=
      (Nat.pow_le_pow_left hC _).trans (Nat.pow_le_pow_right hs
        ((Nat.pow_le_pow_left hD _).trans (Nat.pow_le_pow_right hr hKI)))
    _ ≤ _ := Nat.le_add_left _ _

/-- The exact tagged composition yields a majorant using each constituent
once. In particular no recursion on a new number of factors is introduced. -/
theorem TaggedBound.compose {X Y A B F H : Type} [Nonempty A] [Fintype F]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X}
    {ε β : ℚ} {L M : ℕ → ℕ}
    (q : Y → B) (rep : B → Y) (hrep : ∀ y, R.r y (rep (q y)))
    (outer : TaggedBound (fun j x => q (f j x)) S β L)
    (inner : TaggedBound h R ε M) :
    TaggedBound (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β*ε)
      (fun s => L s * M (innerBudget (Fintype.card F+1) s (L s))) := by
  classical
  intro s k ℓ hk hℓ hp
  let : Nonempty (Fin ℓ) := ⟨⟨0,hp⟩⟩
  obtain ⟨m,hm,hmL,Hm⟩ := outer s k ℓ hk hℓ hp
  let r := Fintype.card F+1
  let p := innerBudget r s (L s)
  have H := innerBudget_cards (K:=Fin k) (I:=Fin m) (C:=Fin ℓ) (D:=Option F)
    r s (L s) (by simpa using hk) (by simpa using hmL) (by simpa using hℓ)
      (by simp [r])
  obtain ⟨n,hn,hnM,Hn⟩ := inner.at (K:=Fin k × Fin m) (C:=((Fin k × Fin m) → Option F) → Fin ℓ) p H.1 H.2
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have Hc := Hm.compose q rep hrep Hn
  exact ⟨m*n,Nat.mul_pos hm hn,Nat.mul_le_mul hmL hnM,
    Hc.reindex (Equiv.refl _) finProdFinEquiv.symm (Equiv.refl _)⟩

/-- Exact tagged amplification, with a majorant using each input bound once. -/
theorem TaggedBound.amplify {G : Type} [Group G] [Fintype G]
    {ε β : ℚ} {L M : ℕ → ℕ}
    (hβ : 0 < β) (outer : TaggedBound (fun g x : G => g*x) ⊤ β L)
    (inner : TaggedBound (fun g x : G => g*x) ⊤ ε M) :
    TaggedBound (fun g x : G => g*x) ⊤ (β+(1-β)*ε)
      (fun s => L s * M (innerBudget (Fintype.card G+Fintype.card G) s (L s))) := by
  classical
  intro s k ℓ hk hℓ hp
  let : Nonempty (Fin ℓ) := ⟨⟨0,hp⟩⟩
  obtain ⟨m,hm,hmL,Hm⟩ := outer s k ℓ hk hℓ hp
  let r := Fintype.card G+Fintype.card G
  let p := innerBudget r s (L s)
  have H := innerBudget_cards (K:=Fin k) (I:=Fin m) (C:=Fin ℓ) (D:=G⊕G)
    r s (L s) (by simpa using hk) (by simpa using hmL) (by simpa using hℓ)
      (by simp [r])
  obtain ⟨n,hn,hnM,Hn⟩ := inner.at (K:=Fin k × Fin m) (C:=((Fin k × Fin m) → G ⊕ G) → Fin ℓ) p H.1 H.2
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have Ha := Hm.amplify hβ Hn
  exact ⟨m*n,Nat.mul_pos hm hn,Nat.mul_le_mul hmL hnM,
    Ha.reindex (Equiv.refl _) finProdFinEquiv.symm (Equiv.refl _)⟩

/-- The amplification majorant, recursively iterating one fixed initial
witness bound; s is unchanged during the iteration. -/
def amplifyBudget (B : ℕ → ℕ) (r j s : ℕ) : ℕ :=
  (fun m => m * B (innerBudget r s m))^[j] (B s)

/-- Conditional on a tagged bound for a positive regular density, this
bounds the actual common lengths at every amplified density. -/
theorem TaggedBound.amplify_iterate {G : Type} [Group G] [Fintype G]
    {ε : ℚ} {B : ℕ → ℕ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (h : TaggedBound (fun g x : G => g*x) ⊤ ε B) (j : ℕ) :
    TaggedBound (fun g x : G => g*x) ⊤ (1-(1-ε)^(j+1))
      (amplifyBudget B (Fintype.card G+Fintype.card G) j) := by
  induction j with
  | zero =>
    have he : amplifyBudget B (Fintype.card G+Fintype.card G) 0 = B := by funext s; rfl
    rw [he]
    simpa using h
  | succ j ih =>
    have hpos : 0 < 1-(1-ε)^(j+1) := by
      have hh : (1-ε)^(j+1) ≤ 1-ε := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (by linarith) (pow_le_one₀ (by linarith) (by linarith))
      linarith
    have H := ih.amplify hpos h
    convert H using 1
    · rw [pow_succ (1-ε) (j+1)]
      ring
    · funext s
      simp only [amplifyBudget,Function.iterate_succ_apply']

/-- Uniform primitive recursiveness of the amplification majorant,
conditional only on primitive recursiveness of the initial tagged bound. -/
theorem primrec_amplifyBudget {B : ℕ → ℕ} (hB : Primrec B) :
    Primrec (fun p : ℕ × ℕ × ℕ => amplifyBudget B p.1 p.2.1 p.2.2) := by
  unfold amplifyBudget
  have hs : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  apply Primrec.nat_iterate (Primrec.fst.comp Primrec.snd) (hB.comp hs)
  apply Primrec.nat_mul.comp₂ Primrec₂.right
  apply hB.comp₂
  have hh : Primrec₂ (fun (p : ℕ × ℕ × ℕ) (m : ℕ) => (p.1,p.2.2,m)) :=
    Primrec₂.pair.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
      (Primrec₂.pair.comp₂ (hs.comp₂ Primrec₂.left) Primrec₂.right)
  exact primrec_innerBudget.comp₂ hh

end Equipartitions
