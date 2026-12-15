module

public import Equipartitions.Quantitative.Operations

/-! # Length expressions

A finite syntax records the actual quantitative witness operations in the
positive-density proof. No closure property is postulated.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- The non-amplification operations of the tagged length proof. A number
at a node is a finite cardinality (observers, block length, or names). -/
inductive LengthExpr where
  | one
  | binary
  | extend (r : ℕ) (e : LengthExpr)
  | expand (r : ℕ) (e : LengthExpr)
  | compose (r : ℕ) (outer inner : LengthExpr)
  deriving Repr

namespace LengthExpr

def eval : LengthExpr → ℕ → ℕ
  | .one, _ => 1
  | .binary, s => binaryTaggedBudget s
  | .extend r e, s => e.eval (extensionBudget r s)
  | .expand r e, s => e.eval s * r
  | .compose r a b, s => a.eval s * b.eval (innerBudget r s (a.eval s))

/-- The expression evaluator uses one recursive value per constituent.
The repeated subexpression in the formula is just its numerical value. -/
theorem primrec_eval (e : LengthExpr) : Primrec e.eval := by
  induction e with
  | one => exact Primrec.const 1
  | binary => exact primrec_binary_tagged_budget
  | extend r e ih =>
    exact ih.comp (primrec_extensionBudget.comp ((Primrec.const r).pair Primrec.id))
  | expand r e ih => exact Primrec.nat_mul.comp ih (Primrec.const r)
  | compose r a b ha hb =>
    exact Primrec.nat_mul.comp ha (hb.comp (primrec_innerBudget.comp
      ((Primrec.const r).pair (Primrec.id.pair ha))))

/-- A bound on the number of majorant calls needed to evaluate a certificate. -/
def cost : LengthExpr → ℕ
  | .one | .binary => 1
  | .extend _ e | .expand _ e => e.cost+1
  | .compose _ a b => a.cost+b.cost+2

/-- Largest cardinality used at any expression node. -/
def parameter : LengthExpr → ℕ
  | .one | .binary => 1
  | .extend r e | .expand r e => max r e.parameter
  | .compose r a b => max r (max a.parameter b.parameter)

end LengthExpr

/-- A family with a witness length certificate, at a specified density. -/
def HasLengthExpr {X A F : Type} (f : F → X → A) (R : Setoid X) (ε : ℚ) : Prop :=
  ∃ e : LengthExpr, TaggedBound f R ε e.eval

/-- This records the actual construction and a positive fixed density. -/
def QuantitativeGood {X A F : Type} (f : F → X → A) (R : Setoid X) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ HasLengthExpr f R ε

theorem HasLengthExpr.primrec_bound {X A F : Type} {f : F → X → A}
    {R : Setoid X} {ε : ℚ} (h : HasLengthExpr f R ε) :
    ∃ B : ℕ → ℕ, Primrec B ∧ TaggedBound f R ε B := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.eval,e.primrec_eval,he⟩

theorem lengthExpr_constant_name {X A F : Type} (f : F → X → A)
    (R : Setoid X) (j : F) (hr : ∀ x y, R.r x y → f j x = f j y) :
    HasLengthExpr f R 1 :=
  ⟨.one,taggedBound_constant_name f R j hr⟩

theorem lengthExpr_binary : HasLengthExpr binaryFamily (⊤ : Setoid Bool) (1/2) :=
  ⟨.binary,binary_tagged_bound⟩

theorem HasLengthExpr.relabel {X A F X' A' F' : Type}
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} (h : HasLengthExpr f R ε)
    (θ : X' → X) (η : A → A') (name : F → F')
    (hn : ∀ j x, f' (name j) x = η (f j (θ x)))
    (hr : ∀ x y, R'.r x y → R.r (θ x) (θ y)) :
    HasLengthExpr f' R' ε := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.relabel θ η name hn hr⟩

theorem HasLengthExpr.mono_family {X A F H : Type}
    {f : F → X → A} {h : H → X → A} {R : Setoid X} {ε : ℚ}
    (hf : HasLengthExpr f R ε) (hn : ∀ i, ∃ j, h j = f i) :
    HasLengthExpr h R ε := by
  classical
  choose name hname using hn
  exact hf.relabel id id name (fun i x => congrFun (hname i) x) (fun _ _ hr => hr)

theorem HasLengthExpr.mono_rel {X A F : Type}
    {f : F → X → A} {R S : Setoid X} {ε : ℚ}
    (h : HasLengthExpr f R ε) (hs : S ≤ R) : HasLengthExpr f S ε := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.mono_rel hs⟩

theorem HasLengthExpr.extend {X A F X' A' F' : Type} [Fintype X']
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} (h : HasLengthExpr f R ε)
    (θ : X' → Option X) (η : A → A') (name : F → F')
    (hn : ∀ j x y, θ x = some y → f' (name j) x = η (f j y))
    (hr : ∀ x y, R'.r x y → x = y ∨
      ∃ a b, θ x = some a ∧ θ y = some b ∧ R.r a b) :
    HasLengthExpr f' R' ε := by
  obtain ⟨e,he⟩ := h
  exact ⟨.extend (Fintype.card X'+1) e,he.extend θ η name hn hr⟩

/-- Transport through a subset or an arbitrary surjection onto the selected
part; outside that part the new equivalence has singleton classes. -/
theorem HasLengthExpr.extend_via {X A F X' A' F' : Type} [Fintype X']
    {f : F → X → A} {f' : F' → X' → A'} {R : Setoid X} {R' : Setoid X'}
    {ε : ℚ} (h : HasLengthExpr f R ε)
    (ι : X → X') (η : A → A') (name : F → F')
    (hn : ∀ j x, f' (name j) (ι x) = η (f j x))
    (hr : ∀ x y, R'.r x y → x = y ∨
      ((∃ a, x = ι a) ∧ (∃ b, y = ι b)))
    (hback : ∀ a b, R'.r (ι a) (ι b) → R.r a b) :
    HasLengthExpr f' R' ε := by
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

theorem HasLengthExpr.compose {X Y A B F H : Type} [Nonempty A] [Fintype F]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X}
    {ε β : ℚ} (inner : HasLengthExpr h R ε)
    (q : Y → B) (rep : B → Y) (hrep : ∀ y, R.r y (rep (q y)))
    (outer : HasLengthExpr (fun j x => q (f j x)) S β) :
    HasLengthExpr (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β*ε) := by
  obtain ⟨a,ha⟩ := outer
  obtain ⟨b,hb⟩ := inner
  exact ⟨.compose (Fintype.card F+1) a b,ha.compose q rep hrep hb⟩

theorem HasLengthExpr.compose_quotient {X Y A F H : Type} [Nonempty A] [Fintype F]
    {f : F → X → Y} {h : H → Y → A} {R : Setoid Y} {S : Setoid X}
    {ε β : ℚ} (inner : HasLengthExpr h R ε)
    (outer : HasLengthExpr (fun j x => Quotient.mk R (f j x)) S β) :
    HasLengthExpr (fun p : H × F => fun x => h p.1 (f p.2 x)) S (β*ε) := by
  classical
  exact inner.compose (Quotient.mk R) Quotient.out
    (fun y => Quotient.exact (Quotient.out_eq _).symm) outer

theorem HasLengthExpr.join {X F H : Type} [Nonempty X] [Fintype H]
    {f : F → X → X} {h : H → X → X} {R S : Setoid X} {ε β : ℚ}
    (inner : HasLengthExpr f R ε) (outer : HasLengthExpr h S β)
    (inv : ∀ j x y, R.r x y → R.r (h j x) (h j y)) :
    HasLengthExpr (fun p : F × H => fun x => f p.1 (h p.2 x)) (R⊔S) (β*ε) := by
  obtain ⟨a,ha⟩ := outer
  obtain ⟨b,hb⟩ := inner
  exact ⟨.compose (Fintype.card H+1) a b,hb.join ha inv⟩

theorem HasLengthExpr.expand {X A B F H J : Type} [Fintype J] [Nonempty J]
    {f : F → X → B} {h : H → X → A} {R : Setoid X} {ε δ : ℚ}
    (outer : HasLengthExpr f R ε)
    (η : B → J → A) (blocks : F → IndexedVariableWord A H J)
    (hd : ∀ j, density (blocks j) = δ)
    (hev : ∀ j x, eval h (blocks j) x = η (f j x)) :
    HasLengthExpr h R (ε*δ) := by
  obtain ⟨e,he⟩ := outer
  exact ⟨.expand (Fintype.card J) e,he.expand η blocks hd hev⟩

/-- The upper density bound follows from an actual nonempty witness. -/
theorem HasLengthExpr.density_le_one {X A F : Type}
    {f : F → X → A} {R : Setoid X} {ε : ℚ} (h : HasLengthExpr f R ε) : ε ≤ 1 := by
  obtain ⟨e,he⟩ := h
  obtain ⟨n,hn,_,H⟩ := he 1 1 1 le_rfl le_rfl (by decide)
  obtain ⟨w,hw,_⟩ := H (fun _ => 0)
  rw [← hw 0]
  exact VariableWord.density_le_one _

/-- For nonempty alphabets the certificate also proves ordinary insensitivity
at the given density, not only a numerical estimate. -/
theorem HasLengthExpr.insensitive {X A F : Type} [Nonempty A]
    {f : F → X → A} {R : Setoid X} {ε : ℚ}
    (h : HasLengthExpr f R ε) (hε : 0 < ε) (hε' : ε ≤ 1) : Insensitive f R ε := by
  obtain ⟨e,he⟩ := h
  refine ⟨hε,hε',fun k ℓ hk hℓ => ?_⟩
  obtain ⟨n,hn,_,H⟩ := he (max k ℓ) k ℓ (le_max_left _ _) (le_max_right _ _) hℓ
  exact ⟨n,hn,H.ordinary⟩

end Equipartitions
