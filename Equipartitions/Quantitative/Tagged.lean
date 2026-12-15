module

public import Equipartitions.Bounds

/-! # Tagged product witnesses

A distinguished extra input exposes the formal word itself. This is a fixed
extension, independent of the arbitrary extensions used in the length
argument. Colours may record a vector of substitutions of the exposed tags.
Constants are always from the original alphabet.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- At the extra input `none`, expose the original formal word; at ordinary
inputs use its usual evaluation, included into the left summand. -/
def taggedEval {X A F I : Type*} (f : F → X → A)
    (w : IndexedVariableWord A F I) : Option X → I → A ⊕ F
  | none => w
  | some x => Sum.inl ∘ eval f w x

@[simp] theorem taggedEval_none {X A F I : Type*} (f : F → X → A)
    (w : IndexedVariableWord A F I) : taggedEval f w none = w := rfl

@[simp] theorem taggedEval_some {X A F I : Type*} (f : F → X → A)
    (w : IndexedVariableWord A F I) (x : X) :
    taggedEval f w (some x) = Sum.inl ∘ eval f w x := rfl

/-- Product witnesses at the specified block and position types and palette.
No arbitrary constants in the tagged alphabet are permitted in the witness. -/
def TaggedAt {X A F : Type*} (f : F → X → A) (R : Setoid X)
    (ε : ℚ) (K I C : Type*) : Prop :=
  ∀ χ : (K → I → A ⊕ F) → C,
    ∃ w : K → IndexedVariableWord A F I,
      (∀ i, density (w i) = ε) ∧
      ∀ xs ys : K → Option X, (∀ i, Option.Rel R.r (xs i) (ys i)) →
        χ (fun i => taggedEval f (w i) (xs i)) =
        χ (fun i => taggedEval f (w i) (ys i))

theorem taggedEval_reindex {X A F I J : Type*}
    (f : F → X → A) (w : IndexedVariableWord A F I) (e : J → I)
    (x : Option X) : taggedEval f (w ∘ e) x = taggedEval f w x ∘ e := by
  cases x <;> rfl

/-- Changing index sets and palette by equivalences preserves the witness. -/
theorem TaggedAt.reindex {X A F K K' I I' C C' : Type*}
    {f : F → X → A} {R : Setoid X} {ε : ℚ}
    (h : TaggedAt f R ε K I C)
    (ek : K' ≃ K) (ei : I' ≃ I) (ec : C ≃ C') :
    TaggedAt f R ε K' I' C' := by
  intro χ
  obtain ⟨w, hw, hc⟩ := h (fun u => ec.symm (χ (fun i => u (ek i) ∘ ei)))
  refine ⟨fun i => w (ek i) ∘ ei, fun i => (density_reindex _ _).trans (hw _),
    fun xs ys hxy => ec.symm.injective ?_⟩
  have H := hc (xs ∘ ek.symm) (ys ∘ ek.symm) (fun i => hxy (ek.symm i))
  simpa only [taggedEval_reindex, Function.comp_apply, Equiv.symm_apply_apply] using H

/-- The extra input costs nothing for a single word: it is related only to
itself. The constants stay in the original alphabet. -/
theorem taggedAt_one {X A F I C : Type*} {f : F → X → A}
    {R : Setoid X} {ε : ℚ}
    (h : ∀ χ : (I → A) → C, ∃ w : IndexedVariableWord A F I,
      density w = ε ∧ ∀ x y, R.r x y →
        χ (eval f w x) = χ (eval f w y)) :
    TaggedAt f R ε (Fin 1) I C := by
  intro χ
  obtain ⟨w, hw, hc⟩ := h (fun u => χ (fun _ => Sum.inl ∘ u))
  refine ⟨fun _ => w, fun _ => hw, fun xs ys hxy => ?_⟩
  have ex : xs = fun _ => xs 0 := funext fun i => congrArg xs (Subsingleton.elim i 0)
  have ey : ys = fun _ => ys 0 := funext fun i => congrArg ys (Subsingleton.elim i 0)
  have hh := hxy 0
  rw [ex, ey]
  generalize hx : xs 0 = x at hh ⊢
  generalize hy : ys 0 = y at hh ⊢
  cases hh with
  | none => rfl
  | some hr => exact hc _ _ hr

/-- The empty product is monochromatic. -/
theorem taggedAt_zero {X A F I C : Type*} {f : F → X → A}
    {R : Setoid X} {ε : ℚ} : TaggedAt f R ε (Fin 0) I C := by
  intro χ
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun xs ys _ => ?_⟩
  congr 1
  funext i
  exact Fin.elim0 i

/-- Rectangular product step with tagged evaluations, at the common
length `a*b`; this version keeps the constants restricted. -/
theorem taggedAt_step {X A F C : Type*} {f : F → X → A} {R : Setoid X} {ε : ℚ}
    (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hprev : TaggedAt f R ε (Fin k) (Fin a) (Option X → C))
    (hlast : TaggedAt f R ε (Fin 1) (Fin b) ((Fin k → Fin a → A ⊕ F) → C)) :
    TaggedAt f R ε (Fin (k+1)) (Fin (a*b)) C := by
  classical
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let e : Fin a × Fin b ≃ Fin (a*b) := finProdFinEquiv
  intro χ
  let left (u : Fin a → A ⊕ F) (i : Fin (a*b)) := u (e.symm i).1
  let right (v : Fin b → A ⊕ F) (i : Fin (a*b)) := v (e.symm i).2
  let χ' (u : Fin k → Fin a → A ⊕ F) (v : Fin b → A ⊕ F) : C :=
    χ (Fin.cons (right v) (fun i => left (u i)))
  obtain ⟨vv,hv0,hc0⟩ := hlast (fun z u => χ' u (z 0))
  let v := vv 0
  have hv : density v = ε := hv0 0
  have hc (x y : Option X) (hxy : Option.Rel R.r x y) :
      (fun u => χ' u (taggedEval f v x)) = (fun u => χ' u (taggedEval f v y)) :=
    hc0 (fun _ => x) (fun _ => y) (fun _ => hxy)
  obtain ⟨u,hu,he⟩ := hprev (fun z x => χ' z (taggedEval f v x))
  let w : Fin (k+1) → VariableWord A F (a*b) :=
    Fin.cons (fun i => v (e.symm i).2) (fun j i => u j (e.symm i).1)
  refine ⟨w,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change density ((fun ij : Fin a × Fin b => v ij.2) ∘ e.symm) = ε
      rw [density_reindex, density_repeat_right, hv]
    · change density ((fun ij : Fin a × Fin b => u j ij.1) ∘ e.symm) = ε
      rw [density_reindex, density_repeat_left, hu]
  · intro xs ys hxy
    let ux := fun j : Fin k => taggedEval f (u j) (xs j.succ)
    let uy := fun j : Fin k => taggedEval f (u j) (ys j.succ)
    have eq (z : Fin (k+1) → Option X) :
        (fun i => taggedEval f (w i) (z i)) =
          Fin.cons (right (taggedEval f v (z 0)))
            (fun j => left (taggedEval f (u j) (z j.succ))) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change taggedEval f (v ∘ fun q => (e.symm q).2) (z 0) = _
        rw [taggedEval_reindex]
        rfl
      · change taggedEval f (u j ∘ fun q => (e.symm q).1) (z j.succ) = _
        rw [taggedEval_reindex]
        rfl
    rw [eq,eq]
    change χ' ux (taggedEval f v (xs 0)) = χ' uy (taggedEval f v (ys 0))
    exact (congrFun (he (fun j => xs j.succ) (fun j => ys j.succ)
      (fun j => hxy j.succ)) (xs 0)).trans
        (congrFun (hc (xs 0) (ys 0) (hxy 0)) uy)

/-- Relabeling for tagged witnesses costs no increase of the palette. -/
theorem TaggedAt.relabel {X A F X' A' F' K I C : Type*}
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} (h : TaggedAt f R ε K I C)
    (θ : X' → X) (η : A → A') (name : F → F')
    (hn : ∀ j x, f' (name j) x = η (f j (θ x)))
    (hr : ∀ x y, R'.r x y → R.r (θ x) (θ y)) :
    TaggedAt f' R' ε K I C := by
  intro χ
  obtain ⟨w,hw,hc⟩ := h (fun u => χ (fun i => Sum.map η name ∘ u i))
  refine ⟨fun i => Sum.map η name ∘ w i,
    fun i => (density_map _ _ _).trans (hw i),fun xs ys hxy => ?_⟩
  have he (v : IndexedVariableWord A F I) (x : Option X') :
      taggedEval f' (Sum.map η name ∘ v) x =
        Sum.map η name ∘ taggedEval f v (x.map θ) := by
    cases x with
    | none => rfl
    | some x =>
      funext i
      cases hi : v i <;> simp [taggedEval,eval,hi,hn]
  simp_rw [he]
  apply hc
  intro i
  have hh := hxy i
  generalize hx : xs i = x at hh ⊢
  generalize hy : ys i = y at hh ⊢
  cases hh with
  | none => exact Option.Rel.none
  | some h => exact Option.Rel.some (hr _ _ h)

/-- Extension and relabeling using the tagged witnesses. New inputs may
evaluate the named maps arbitrarily, but are singleton classes. The
extension consumes only one vector palette, indexed by tuples of inputs,
and keeps all constants in the image of the original alphabet. -/
theorem TaggedAt.extend {X A F X' A' F' K I C : Type*}
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ}
    (h : TaggedAt f R ε K I ((K → Option X') → C))
    (θ : X' → Option X) (η : A → A') (name : F → F')
    (hn : ∀ j x y, θ x = some y → f' (name j) x = η (f j y))
    (hr : ∀ x y, R'.r x y → x = y ∨
      ∃ a b, θ x = some a ∧ θ y = some b ∧ R.r a b) :
    TaggedAt f' R' ε K I C := by
  let input (x : Option X') : Option X := x.bind θ
  let trans (x : Option X') (a : A ⊕ F) : A' ⊕ F' :=
    a.elim (Sum.inl ∘ η) (fun j => match x with
      | none => Sum.inr (name j)
      | some z => Sum.inl (f' (name j) z))
  have hrel (x y : Option X') (hxy : Option.Rel R'.r x y) :
      Option.Rel R.r (input x) (input y) := by
    cases hxy with
    | none => exact Option.Rel.none
    | some h =>
      rename_i a b
      change Option.Rel R.r (θ a) (θ b)
      rcases hr _ _ h with rfl | ⟨c,d,ha,hb,hab⟩
      · cases hh : θ a with
        | none => exact Option.Rel.none
        | some c => exact Option.Rel.some (R.refl c)
      ·
        rw [ha,hb]
        exact Option.Rel.some hab
  have he (w : IndexedVariableWord A F I) (x y : Option X')
      (hxy : Option.Rel R'.r x y) :
      trans x ∘ taggedEval f w (input y) =
        taggedEval f' (Sum.map η name ∘ w) y := by
    cases hxy with
    | none => rfl
    | some h =>
      rename_i a b
      rcases hr a b h with rfl | ⟨c,d,hc,hd,hcd⟩
      · cases hb : θ a with
        | none =>
          funext i
          cases hi : w i <;> simp [input,trans,hb,taggedEval,eval,hi]
        | some c =>
          funext i
          cases hi : w i <;> simp [input,trans,hb,taggedEval,eval,hi,hn _ _ _ hb]
      · funext i
        cases hi : w i <;> simp [input,trans,hd,taggedEval,eval,hi,hn _ _ _ hd]
  intro χ
  obtain ⟨w,hw,hc⟩ := h (fun u xs => χ (fun i => trans (xs i) ∘ u i))
  refine ⟨fun i => Sum.map η name ∘ w i,
    fun i => (density_map _ _ _).trans (hw i),fun xs ys hxy => ?_⟩
  have hrfl (x : Option X') : Option.Rel R'.r x x := by
    cases x with
    | none => exact Option.Rel.none
    | some a => exact Option.Rel.some (R'.refl a)
  have ex : (fun i => taggedEval f' (Sum.map η name ∘ w i) (xs i)) =
      (fun i => trans (xs i) ∘ taggedEval f (w i) (input (xs i))) :=
    funext fun i => (he _ _ _ (hrfl _)).symm
  have ey : (fun i => taggedEval f' (Sum.map η name ∘ w i) (ys i)) =
      (fun i => trans (xs i) ∘ taggedEval f (w i) (input (ys i))) :=
    funext fun i => (he _ _ _ (hxy i)).symm
  rw [ex,ey]
  exact congrFun (hc (input ∘ xs) (input ∘ ys) (fun i => hrel _ _ (hxy i))) xs

/-- Drop the tag observer without increasing the length. -/
theorem TaggedAt.ordinary {X A F K I C : Type*} [Nonempty A]
    {f : F → X → A} {R : Setoid X} {ε : ℚ}
    (h : TaggedAt f R ε K I C) (χ : (K → I → A) → C) :
    ∃ w : K → IndexedVariableWord A F I, (∀ i, density (w i) = ε) ∧
      ∀ xs ys : K → X, (∀ i, R.r (xs i) (ys i)) →
        χ (fun i => eval f (w i) (xs i)) = χ (fun i => eval f (w i) (ys i)) := by
  classical
  obtain ⟨w,hw,hc⟩ := h (fun u => χ (fun i => Sum.elim id (fun _ => Classical.arbitrary A) ∘ u i))
  refine ⟨w,hw,fun xs ys hxy => ?_⟩
  exact hc (some ∘ xs) (some ∘ ys) (fun i => Option.Rel.some (hxy i))


end Equipartitions
