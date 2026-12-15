module

public import Equipartitions.Quantitative.Majorants

/-! # Further tagged witness operations

Joins, transfer, and block expansion preserve the same style of majorants.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- Coordinatewise equality of the colours follows from equality for every
one-coordinate replacement, in an arbitrary context. -/
theorem color_tuple_congr {K X C : Type*} [Fintype K] [DecidableEq K]
    (c : (K → X) → C) (r : X → X → Prop)
    (h : ∀ i (z : K → X) a b, r a b →
      c (Function.update z i a) = c (Function.update z i b))
    (xs ys : K → X) (hxy : ∀ i, r (xs i) (ys i)) :
    c xs = c ys := by
  classical
  have H (s : Finset K) :
      c xs = c (fun i => if i ∈ s then ys i else xs i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let z (j : K) := if j ∈ s then ys j else xs j
      have e₀ : Function.update z i (xs i) = z := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z,hi]
        · simp [Function.update_of_ne hj]
      have e₁ : Function.update z i (ys i) =
          fun j => if j ∈ insert i s then ys j else xs j := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [Finset.mem_insert,hj,z]
      exact ih.trans (by simpa only [e₀,e₁] using h i z (xs i) (ys i) (hxy i))
  simpa using H Finset.univ

/-- If all named maps identify R-related points, the tagged product property
for S automatically holds for their join. The exposed tags cause no problem
because a comparison with the extra observer must be trivial. -/
theorem TaggedAt.join_rel {X A F K I C : Type*} [Fintype K]
    {f : F → X → A} {R S : Setoid X} {ε : ℚ}
    (h : TaggedAt f S ε K I C)
    (inv : ∀ j x y, R.r x y → f j x = f j y) :
    TaggedAt f (R⊔S) ε K I C := by
  classical
  intro χ
  obtain ⟨w,hw,hc⟩ := h χ
  refine ⟨w,hw,fun xs ys hxy => ?_⟩
  let c (z : K → Option X) : C := χ (fun i => taggedEval f (w i) (z i))
  change c xs = c ys
  apply color_tuple_congr c _ _ xs ys hxy
  intro i z a b hab
  cases hab with
  | none => rfl
  | some hab =>
    rename_i a b
    let d (x : X) := c (Function.update z i (some x))
    have hR : R ≤ Setoid.ker d := by
      intro x y hr
      change d x = d y
      unfold d c
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self,taggedEval_some]
        funext p
        cases hp : w i p <;> simp [eval,hp,inv _ _ _ hr]
      · simp [Function.update_of_ne hj]
    have hS : S ≤ Setoid.ker d := by
      intro x y hs
      apply hc
      intro j
      by_cases hj : j = i
      · subst j; simp only [Function.update_self]; exact Option.Rel.some hs
      · simp only [Function.update_of_ne hj]
        cases z j with
        | none => exact Option.Rel.none
        | some a => exact Option.Rel.some (S.refl a)
    exact (sup_le hR hS) hab

/-- Join at specified tagged lengths, with the same composition palette. -/
theorem TaggedAt.join {X F H K I J C : Type*}
    [Nonempty X] [Fintype K] [Fintype I] [Nonempty I] [Finite J] [Nonempty J]
    {f : F → X → X} {h : H → X → X} {R S : Setoid X} {ε β : ℚ}
    (inner : TaggedAt f R ε (K × I) J (((K × I) → Option H) → C))
    (outer : TaggedAt h S β K I C)
    (inv : ∀ j x y, R.r x y → R.r (h j x) (h j y)) :
    TaggedAt (fun p : F × H => fun x => f p.1 (h p.2 x)) (R⊔S) (β*ε) K (I×J) C := by
  classical
  have hq := outer.relabel id (Quotient.mk R) id
    (f':=fun j x => Quotient.mk R (h j x)) (R':=S) (fun _ _ => rfl) (fun _ _ h => h)
  have hj := hq.join_rel (R:=R) (fun j x y hr => Quotient.sound (inv j x y hr))
  exact hj.compose (Quotient.mk R) Quotient.out
    (fun y => Quotient.exact (Quotient.out_eq _).symm) inner

/-- A fixed substitution of formal symbols by blocks uses no further palette
enlargement in the tagged formulation. -/
theorem TaggedAt.expand {X A B F H K I J C : Type*}
    [Fintype I] [Nonempty I] [Finite J] [Nonempty J]
    {f : F → X → B} {h : H → X → A} {R : Setoid X} {ε δ : ℚ}
    (outer : TaggedAt f R ε K I C) (η : B → J → A)
    (blocks : F → IndexedVariableWord A H J)
    (hd : ∀ j, density (blocks j) = δ)
    (hev : ∀ j x, eval h (blocks j) x = η (f j x)) :
    TaggedAt h R (ε*δ) K (I×J) C := by
  classical
  let block (a : B ⊕ F) : IndexedVariableWord A H J :=
    a.elim (fun b => Sum.inl ∘ η b) blocks
  intro χ
  obtain ⟨u,hu,hc⟩ := outer (fun z => χ (fun k ij => block (z k ij.1) ij.2))
  let w : K → IndexedVariableWord A H (I×J) :=
    fun k ij => block (u k ij.1) ij.2
  refine ⟨w,?_,?_⟩
  · intro k
    change density (fun ij : I × J => block (u k ij.1) ij.2) = _
    rw [density_blocks (u k) (fun i => block (u k i)) δ 0]
    · rw [hu]; ring
    · intro i
      cases hi : u k i <;> simp [block,hd,Function.comp_def]
  · have eq (xs : K → Option X) :
        (fun k => taggedEval h (w k) (xs k)) =
          (fun k ij => block (taggedEval f (u k) (xs k) ij.1) ij.2) := by
      funext k ij
      cases hx : xs k with
      | none => simp [w]
      | some x =>
        cases hi : u k ij.1 with
        | inl b => simp [w,block,taggedEval,eval,hi]
        | inr j => simpa [w,block,taggedEval,eval,hi] using
            congrArg (Sum.inl : A → A ⊕ H) (congrFun (hev j x) ij.2)
    intro xs ys hxy
    rw [eq,eq]
    exact hc xs ys hxy

/-- A map constant on R-classes gives a tagged witness of length one
for any number of factors and colours. -/
theorem taggedBound_constant_name {X A F : Type} (f : F → X → A)
    (R : Setoid X) (j : F) (hr : ∀ x y, R.r x y → f j x = f j y) :
    TaggedBound f R 1 (fun _ => 1) := by
  intro s k ℓ _ _ _
  refine ⟨1,by omega,le_rfl,fun χ => ⟨fun _ _ => .inr j,fun _ => ?_,?_⟩⟩
  · exact density_variables (fun _ : Fin 1 => j)
  · intro xs ys hxy
    congr 1
    funext i p
    have hh := hxy i
    generalize hx : xs i = x at hh ⊢
    generalize hy : ys i = y at hh ⊢
    cases hh with
    | none => rfl
    | some hh => simp [taggedEval,eval,hr _ _ hh]

/-- Relation weakening. -/
theorem TaggedBound.mono_rel {X A F : Type}
    {f : F → X → A} {R S : Setoid X} {ε : ℚ} {B : ℕ → ℕ}
    (h : TaggedBound f R ε B) (hSR : S ≤ R) : TaggedBound f S ε B := by
  intro s k ℓ hk hℓ hp
  obtain ⟨n,hn,hN,H⟩ := h s k ℓ hk hℓ hp
  refine ⟨n,hn,hN,fun χ => ?_⟩
  obtain ⟨w,hw,hc⟩ := H χ
  refine ⟨w,hw,fun xs ys hxy => hc xs ys ?_⟩
  intro i
  have hh := hxy i
  generalize hx : xs i = x at hh ⊢
  generalize hy : ys i = y at hh ⊢
  cases hh with
  | none => exact Option.Rel.none
  | some hr => exact Option.Rel.some (hSR hr)

/-- Relabeling preserves the majorant. -/
theorem TaggedBound.relabel {X A F X' A' F' : Type}
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} {B : ℕ → ℕ} (h : TaggedBound f R ε B)
    (θ : X' → X) (η : A → A') (name : F → F')
    (hn : ∀ j x, f' (name j) x = η (f j (θ x)))
    (hr : ∀ x y, R'.r x y → R.r (θ x) (θ y)) :
    TaggedBound f' R' ε B := by
  intro s k ℓ hk hℓ hp
  obtain ⟨n,hn',hN,H⟩ := h s k ℓ hk hℓ hp
  exact ⟨n,hn',hN,H.relabel θ η name hn hr⟩

/-- Extend across singleton classes, at the exact vector palette bound. -/
theorem TaggedBound.extend {X A F X' A' F' : Type} [Fintype X']
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} {B : ℕ → ℕ} (h : TaggedBound f R ε B)
    (θ : X' → Option X) (η : A → A') (name : F → F')
    (hn : ∀ j x y, θ x = some y → f' (name j) x = η (f j y))
    (hr : ∀ x y, R'.r x y → x = y ∨
      ∃ a b, θ x = some a ∧ θ y = some b ∧ R.r a b) :
    TaggedBound f' R' ε (fun s => B (extensionBudget (Fintype.card X'+1) s)) := by
  classical
  intro s k ℓ hk hℓ hp
  let : Nonempty (Fin ℓ) := ⟨⟨0,hp⟩⟩
  let p := extensionBudget (Fintype.card X'+1) s
  have hs := hp.trans_le hℓ
  have hC : Fintype.card ((Fin k → Option X') → Fin ℓ) ≤ p := by
    simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,p,extensionBudget]
    exact ((Nat.pow_le_pow_left hℓ _).trans (Nat.pow_le_pow_right hs
      (Nat.pow_le_pow_right (by omega) hk))).trans (Nat.le_add_left _ _)
  obtain ⟨n,hn',hN,H⟩ := h.at (K:=Fin k) p (by simpa [p,extensionBudget] using hk.trans (Nat.le_add_right s (s^((Fintype.card X'+1)^s)))) hC
  exact ⟨n,hn',hN,H.extend θ η name hn hr⟩

theorem TaggedBound.join {X F H : Type} [Nonempty X] [Fintype H]
    {f : F → X → X} {h : H → X → X} {R S : Setoid X} {ε β : ℚ}
    {L M : ℕ → ℕ} (inner : TaggedBound f R ε M)
    (outer : TaggedBound h S β L)
    (inv : ∀ j x y, R.r x y → R.r (h j x) (h j y)) :
    TaggedBound (fun p : F × H => fun x => f p.1 (h p.2 x)) (R⊔S) (β*ε)
      (fun s => L s * M (innerBudget (Fintype.card H+1) s (L s))) := by
  classical
  have hq : TaggedBound (fun j x => Quotient.mk R (h j x)) (R⊔S) β L := by
    intro s k ℓ hk hℓ hp
    obtain ⟨m,hm,hM,H⟩ := outer s k ℓ hk hℓ hp
    have hq' := H.relabel id (Quotient.mk R) id (f':=fun j x => Quotient.mk R (h j x))
      (R':=S) (fun _ _ => rfl) (fun _ _ h => h)
    exact ⟨m,hm,hM,hq'.join_rel (R:=R) (fun j x y hr => Quotient.sound (inv j x y hr))⟩
  exact hq.compose (Quotient.mk R) Quotient.out
    (fun y => Quotient.exact (Quotient.out_eq _).symm) inner

/-- Fixed block expansion multiplies the given witness bound by the length
of the block, with no change in the colour parameter. -/
theorem TaggedBound.expand {X A B F H J : Type} [Fintype J] [Nonempty J]
    {f : F → X → B} {h : H → X → A} {R : Setoid X} {ε δ : ℚ}
    {L : ℕ → ℕ} (outer : TaggedBound f R ε L)
    (η : B → J → A) (blocks : F → IndexedVariableWord A H J)
    (hd : ∀ j, density (blocks j) = δ)
    (hev : ∀ j x, eval h (blocks j) x = η (f j x)) :
    TaggedBound h R (ε*δ) (fun s => L s * Fintype.card J) := by
  classical
  intro s k ℓ hk hℓ hp
  obtain ⟨m,hm,hM,H⟩ := outer s k ℓ hk hℓ hp
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have He := H.expand η blocks hd hev
  let e : Fin m × J ≃ Fin (m*Fintype.card J) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin J)).trans finProdFinEquiv
  exact ⟨m*Fintype.card J,Nat.mul_pos hm Fintype.card_pos,Nat.mul_le_mul_right _ hM,
    He.reindex (Equiv.refl _) e.symm (Equiv.refl _)⟩

end Equipartitions
