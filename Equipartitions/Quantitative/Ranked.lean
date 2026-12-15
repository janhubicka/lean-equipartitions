module

public import Equipartitions.Quantitative.Expressions

/-! # Ranked length certificates

A rank bounds both the number of numerical operations and the cardinalities
appearing in them. It is additive under the three expression constructors.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

def LengthExpr.rank : LengthExpr → ℕ
  | .one | .binary => 1
  | .extend r e | .expand r e => e.rank+r+1
  | .compose r a b => a.rank+b.rank+r+2

def RankedExpr {X A F : Type} (f : F → X → A) (R : Setoid X) (ε : ℚ) (c : ℕ) : Prop :=
  ∃ e : LengthExpr, e.rank ≤ c ∧ TaggedBound f R ε e.eval

theorem RankedExpr.mono {X A F : Type} {f : F → X → A} {R : Setoid X} {ε : ℚ}
    {c d : ℕ} (h : RankedExpr f R ε c) (hle : c ≤ d) : RankedExpr f R ε d := by
  obtain ⟨e,he,H⟩ := h
  exact ⟨e,he.trans hle,H⟩

theorem RankedExpr.forget {X A F : Type} {f : F → X → A} {R : Setoid X} {ε : ℚ}
    {c : ℕ} (h : RankedExpr f R ε c) : HasLengthExpr f R ε := by
  obtain ⟨e,_,H⟩ := h
  exact ⟨e,H⟩

theorem ranked_constant_name {X A F : Type} (f : F → X → A)
    (R : Setoid X) (j : F) (hr : ∀ x y, R.r x y → f j x = f j y) :
    RankedExpr f R 1 1 :=
  ⟨.one,le_rfl,taggedBound_constant_name f R j hr⟩

theorem ranked_binary : RankedExpr binaryFamily (⊤ : Setoid Bool) (1/2) 1 :=
  ⟨.binary,le_rfl,binary_tagged_bound⟩

theorem RankedExpr.relabel {X A F X' A' F' : Type}
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} {c : ℕ} (h : RankedExpr f R ε c)
    (θ : X' → X) (η : A → A') (name : F → F')
    (hn : ∀ j x, f' (name j) x = η (f j (θ x)))
    (hr : ∀ x y, R'.r x y → R.r (θ x) (θ y)) :
    RankedExpr f' R' ε c := by
  obtain ⟨e,hrank,he⟩ := h
  exact ⟨e,hrank,he.relabel θ η name hn hr⟩

theorem RankedExpr.mono_family {X A F H : Type}
    {f : F → X → A} {h : H → X → A} {R : Setoid X} {ε : ℚ} {c : ℕ}
    (hf : RankedExpr f R ε c) (hn : ∀ i, ∃ j, h j = f i) :
    RankedExpr h R ε c := by
  classical
  choose name hname using hn
  exact hf.relabel id id name (fun i x => congrFun (hname i) x) (fun _ _ hr => hr)

theorem RankedExpr.mono_rel {X A F : Type}
    {f : F → X → A} {R S : Setoid X} {ε : ℚ} {c : ℕ}
    (h : RankedExpr f R ε c) (hs : S ≤ R) : RankedExpr f S ε c := by
  obtain ⟨e,hrank,he⟩ := h
  exact ⟨e,hrank,he.mono_rel hs⟩

theorem RankedExpr.extend {X A F X' A' F' : Type} [Fintype X']
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} {c : ℕ} (h : RankedExpr f R ε c)
    (θ : X' → Option X) (η : A → A') (name : F → F')
    (hn : ∀ j x y, θ x = some y → f' (name j) x = η (f j y))
    (hr : ∀ x y, R'.r x y → x = y ∨
      ∃ a b, θ x = some a ∧ θ y = some b ∧ R.r a b) :
    RankedExpr f' R' ε (c+Fintype.card X'+2) := by
  obtain ⟨e,hrank,he⟩ := h
  exact ⟨.extend (Fintype.card X'+1) e,by simp [LengthExpr.rank]; omega,he.extend θ η name hn hr⟩

/-- Transport through a subset or an arbitrary surjection onto the selected
part; outside that part the new equivalence has singleton classes. -/
theorem RankedExpr.extend_via {X A F X' A' F' : Type} [Fintype X']
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} {c : ℕ} (h : RankedExpr f R ε c)
    (ι : X → X') (η : A → A') (name : F → F')
    (hn : ∀ j x, f' (name j) (ι x) = η (f j x))
    (hr : ∀ x y, R'.r x y → x = y ∨
      ((∃ a, x = ι a) ∧ (∃ b, y = ι b)))
    (hback : ∀ a b, R'.r (ι a) (ι b) → R.r a b) :
    RankedExpr f' R' ε (c+Fintype.card X'+2) := by
  classical
  let θ (x : X') : Option X := if hx : ∃ a, x = ι a then some hx.choose else none
  have ht (x : X') (a : X) (hx : θ x = some a) : x = ι a := by
    unfold θ at hx
    split at hx
    · simp only [Option.some.injEq] at hx
      rw [← hx]
      exact ‹∃ a, x = ι a›.choose_spec
    · contradiction
  refine h.extend θ η name (fun j x y hy => by rw [ht x y hy]; exact hn j y) ?_
  intro x y hxy
  rcases hr x y hxy with rfl | ⟨ha,hb⟩
  · exact Or.inl rfl
  · have ea : θ x = some ha.choose := dite_eq_left ha
    have eb : θ y = some hb.choose := dite_eq_left hb
    exact Or.inr ⟨_,_,ea,eb,hback _ _ (ha.choose_spec ▸ hb.choose_spec ▸ hxy)⟩

theorem RankedExpr.compose {X Y A B F H : Type} [Nonempty A] [Fintype F]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X}
    {ε β : ℚ} {c d : ℕ} (inner : RankedExpr h R ε c)
    (q : Y → B) (rep : B → Y) (hrep : ∀ y, R.r y (rep (q y)))
    (outer : RankedExpr (fun j x => q (f j x)) S β d) :
    RankedExpr (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β*ε) (d+c+Fintype.card F+3) := by
  obtain ⟨a,hra,ha⟩ := outer
  obtain ⟨b,hrb,hb⟩ := inner
  exact ⟨.compose (Fintype.card F+1) a b,by simp [LengthExpr.rank]; omega,ha.compose q rep hrep hb⟩

theorem RankedExpr.compose_quotient {X Y A F H : Type} [Nonempty A] [Fintype F]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X}
    {ε β : ℚ} {c d : ℕ} (inner : RankedExpr h R ε c)
    (outer : RankedExpr (fun j x => Quotient.mk R (f j x)) S β d) :
    RankedExpr (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β*ε) (d+c+Fintype.card F+3) := by
  classical
  exact inner.compose (Quotient.mk R) Quotient.out
    (fun y => Quotient.exact (Quotient.out_eq _).symm) outer

theorem RankedExpr.join {X F H : Type} [Nonempty X] [Fintype H]
    {f : F → X → X} {h : H → X → X} {R S : Setoid X} {ε β : ℚ} {c d : ℕ}
    (inner : RankedExpr f R ε c) (outer : RankedExpr h S β d)
    (inv : ∀ j x y, R.r x y → R.r (h j x) (h j y)) :
    RankedExpr (fun p : F × H => fun x => f p.1 (h p.2 x)) (R⊔S) (β*ε) (d+c+Fintype.card H+3) := by
  obtain ⟨a,hra,ha⟩ := outer
  obtain ⟨b,hrb,hb⟩ := inner
  exact ⟨.compose (Fintype.card H+1) a b,by simp [LengthExpr.rank]; omega,hb.join ha inv⟩

theorem RankedExpr.expand {X A B F H J : Type} [Fintype J] [Nonempty J]
    {f : F → X → B} {h : H → X → A} {R : Setoid X} {ε δ : ℚ} {c : ℕ}
    (outer : RankedExpr f R ε c)
    (η : B → J → A) (blocks : F → IndexedVariableWord A H J)
    (hd : ∀ j, density (blocks j) = δ)
    (hev : ∀ j x, eval h (blocks j) x = η (f j x)) :
    RankedExpr h R (ε*δ) (c+Fintype.card J+1) := by
  obtain ⟨e,hrank,he⟩ := outer
  exact ⟨.expand (Fintype.card J) e,by simp [LengthExpr.rank]; omega,he.expand η blocks hd hev⟩


end Equipartitions
