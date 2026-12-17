/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.HalesJewett.Involution
public import Equipartitions.Words.Rearrangements

/-! # Positive density for symmetric groups and arbitrary finite groups

This follows the simultaneous induction in the manuscript. We use its
one-sided quotient factorization: the converse description of the fibers
of the split-letter map is not needed. All permutation groups are mathlib's
`Equiv.Perm`.
-/

@[expose] public section
set_option autoImplicit false

namespace Equipartitions
open VariableWord

/-- Positive fixed density for the left regular action. -/
def RegularGood (G : Type*) [Group G] : Prop :=
  Good (fun g x : G => g * x)

/-- All the rows are rearrangements of one another. -/
def RearrangedRows {X I A : Type*} (rows : X → I → A) : Prop :=
  ∀ x y, content (rows x) = content (rows y)

/-- Internal induction assertion for coordinate families. We work in universe
zero and then transport the result to arbitrary finite types by equivalences. -/
def CoordinateGood (n : ℕ) : Prop :=
  ∀ (A X : Type) [Fintype A] [Fintype X] [Nonempty X],
    ∀ rows : X → Word A n, RearrangedRows rows →
      Good (fun j : Fin n => fun x => rows x j)

/-- Identify `b` with `a`, leaving all other letters unchanged. -/
noncomputable def collapseLetter {A : Type*} [DecidableEq A] (a b : A) (hab : a ≠ b) (x : A) :
    {y : A // y ≠ b} := if hx : x = b then ⟨a, hab⟩ else ⟨x, hx⟩

theorem collapseLetter_eq {A : Type*} [DecidableEq A] {a b : A} (hab : a ≠ b) {x y : A}
    (h : collapseLetter a b hab x = collapseLetter a b hab y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have h' := congrArg Subtype.val h
  by_cases hx : x = b <;> by_cases hy : y = b <;> simp_all [collapseLetter]

/-- A map of alphabets preserves rearrangement of rows. -/
theorem RearrangedRows.map {X I A B : Type*} [Finite I] {rows : X → I → A}
    (h : RearrangedRows rows) (f : A → B) : RearrangedRows (fun x => f ∘ rows x) := by
  intro x y
  obtain ⟨p, hp⟩ := (content_eq_iff _ _).1 (h x y)
  exact (content_eq_iff _ _).2 ⟨p, by funext i; exact congrArg f (congrFun hp i)⟩

/-- The two-block positions used in the split-letter construction. -/
def splitWord {n : ℕ} {A : Type*} (u' : Word A n) (j : Fin (n+2)) :
    IndexedVariableWord A (Fin (n+2)) (Fin (n+1) ⊕ Fin (n+1)) :=
  Sum.elim (fun i => Sum.inr (j.succAbove i)) (Fin.cons (Sum.inr j) (fun i => Sum.inl (u' i)))

/-- There are exactly `n+2` variables in a split-letter block. -/
theorem splitWord_density {n : ℕ} {A : Type*} (u' : Word A n) (j : Fin (n+2)) :
    density (splitWord u' j) = (n+2 : ℚ) / (2*(n+1)) := by
  classical
  have hcount : variableCount (splitWord u' j) = n+2 := by
    unfold variableCount
    rw [count.sum]
    have hL : count (fun i : Fin (n+1) => isVariable (splitWord u' j (Sum.inl i))) = n+1 := by
      simp [splitWord, isVariable]
    have hR : count (fun i : Fin (n+1) => isVariable (splitWord u' j (Sum.inr i))) = 1 := by
      have h : count (fun i : Fin (n+1) => isVariable (splitWord u' j (Sum.inr i))) = count (fun i : Fin (n+1) => i = 0) := by
        apply count.eq_of_iff
        intro i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [splitWord]
      rw [h]
      simp [count, Nat.card_eq_fintype_card]
    omega
  simp [density, hcount, Nat.cast_add]
  ring_nf

theorem eval_splitWord {X A : Type*} {n : ℕ} (rows : X → Word A (n+2)) (u' : Word A n)
    (j : Fin (n+2)) (x : X) :
    eval (fun j x => rows x j) (splitWord u' j) x =
      Sum.elim (rows x ∘ j.succAbove) (Fin.cons (rows x j) u') := by
  funext pos
  cases pos with
  | inl i => rfl
  | inr i =>
      refine Fin.cases (motive := fun l : Fin (n+1) => eval (fun j x => rows x j) (splitWord u' j) x (.inr l) = (Fin.cons (rows x j) u' : Word A (n+1)) l) ?_ (fun k => ?_) i <;> simp [eval, splitWord]

/-- Permute the positions within the two blocks, possibly exchanging them.
These are permutations of the position type, not a new group definition. -/
def twoBlockPermutation (I : Type*) (p : (Equiv.Perm I × Equiv.Perm I) × Bool) : Equiv.Perm (I ⊕ I) :=
  (Equiv.sumCongr p.1.1.symm p.1.2.symm).trans
    (if p.2 then Equiv.sumComm I I else Equiv.refl _)

/-- The split-letter construction needs only this implication: equal letters
or the two identified letters give the same class in the join relation. -/
theorem split_factor {n : ℕ} {X A : Type} [Fintype A]
    [Fintype X] (rows : X → Word A (n+2)) (hr : RearrangedRows rows)
    (x₀ : X) (bpos : Fin (n+1)) :
    let a := rows x₀ 0
    let b := rows x₀ bpos.succ
    let u' : Word A n := rows x₀ ∘ Fin.succ ∘ bpos.succAbove
    let W := Word A (n+1)
    let R₀ : Setoid W := Setoid.ker content
    let R : Setoid (W × W) := R₀.prod R₀ ⊔ involutionRel Prod.swap Prod.swap_swap
    let J (j : Fin (n+2)) (x : X) : W × W := (rows x ∘ j.succAbove, Fin.cons (rows x j) u')
    ∀ x y i j, (rows x i = rows y j ∨ (rows x i = a ∧ rows y j = b) ∨
      (rows x i = b ∧ rows y j = a)) → R.r (J i x) (J j y) := by
  classical
  dsimp only
  intro x y i j h
  let a := rows x₀ 0
  let b := rows x₀ bpos.succ
  let u' : Word A n := rows x₀ ∘ Fin.succ ∘ bpos.succAbove
  let W := Word A (n+1)
  let R₀ : Setoid W := Setoid.ker content
  let R : Setoid (W×W) := R₀.prod R₀ ⊔ involutionRel Prod.swap Prod.swap_swap
  let J (j : Fin (n+2)) (x : X) : W×W := (rows x ∘ j.succAbove, Fin.cons (rows x j) u')
  change R.r (J i x) (J j y)
  have hbase (c : A) : content (rows x₀) c = (if a = c then 1 else 0) +
      (if b = c then 1 else 0) + content u' c := by
    rw [content_delete (rows x₀) 0 c, Fin.succAbove_zero,
      content_delete (rows x₀ ∘ Fin.succ) bpos c]
    simp only [a,b,u',Function.comp_assoc,Function.comp_apply]
    omega
  have hswap (x y : X) (i j : Fin (n+2)) (hi : rows x i = a) (hj : rows y j = b) : R.r (J i x) (J j y) := by
    have hdel (x : X) (i : Fin (n+2)) (d e : A)
        (hi : rows x i = d) (hab : (∀ c : A, (if d = c then 1 else 0) + (if e = c then 1 else 0) =
          (if a = c then 1 else 0) + (if b = c then 1 else 0))) :
        content (rows x ∘ i.succAbove) = content (Fin.cons e u') := by
      funext c
      have h₁ := content_delete (rows x) i c
      have h₂ := congrFun (hr x x₀) c
      have h₃ := content_cons c e u'
      rw [hi] at h₁
      have hb := hbase c
      have he := hab c
      omega
    have h1 := hdel x i a b hi (fun _ => rfl)
    have h2 := hdel y j b a hj (fun _ => by omega)
    have hp : (R₀.prod R₀).r (J i x) (Prod.swap (J j y)) := by
      constructor
      · change content (rows x ∘ i.succAbove) = content (Fin.cons (rows y j) u')
        rw [hj, h1]
      · change content (Fin.cons (rows x i) u') = content (rows y ∘ j.succAbove)
        rw [hi, h2]
    exact R.trans ((le_sup_left : R₀.prod R₀ ≤ R) hp)
      ((le_sup_right : involutionRel Prod.swap Prod.swap_swap ≤ R) (Or.inr rfl))
  rcases h with he | ⟨ha,hb⟩ | ⟨hb,ha⟩
  · apply (le_sup_left : R₀.prod R₀ ≤ R)
    constructor
    · change content (rows x ∘ i.succAbove) = content (rows y ∘ j.succAbove)
      funext c
      have h₁ := content_delete (rows x) i c
      have h₂ := content_delete (rows y) j c
      have h₃ := congrFun (hr x y) c
      rw [he] at h₁
      omega
    · change content (Fin.cons (rows x i) u') = content (Fin.cons (rows y j) u')
      rw [he]
  · exact hswap x y i j ha hb
  · exact R.symm (hswap y x j i ha hb)

/-- The alphabet induction at a fixed length: a smaller symmetric group
suffices for the coordinate assertion at the next length. -/
theorem coordinate_step (n : ℕ) (hsmall : RegularGood (Equiv.Perm (Fin (n+1)))) :
    CoordinateGood (n+2) := by
  classical
  have hmain : ∀ t : ℕ, ∀ (A X : Type) [Fintype A] [Fintype X] [Nonempty X],
      Fintype.card A = t → ∀ rows : X → Word A (n+2), RearrangedRows rows →
      Good (fun j : Fin (n+2) => fun x => rows x j) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro A X _ _ _ hcard rows hr
      let x₀ : X := Classical.choice inferInstance
      by_cases hconst : ∀ j : Fin (n+1), rows x₀ j.succ = rows x₀ 0
      · have hval (x : X) (j : Fin (n+2)) : rows x j = rows x₀ 0 := by
          obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 (hr x₀ x)
          rw [← congrFun hp j]
          change rows x₀ (p j) = rows x₀ 0
          exact Fin.cases (motive := fun l : Fin (n+2) => rows x₀ l = rows x₀ 0) rfl hconst (p j)
        exact ⟨1, insensitive_of_constant_name _ _ 0 (fun x y _ => (hval x 0).trans (hval y 0).symm)⟩
      push Not at hconst
      obtain ⟨bpos, hbpos⟩ := hconst
      let a := rows x₀ 0
      let b := rows x₀ bpos.succ
      have hab : a ≠ b := Ne.symm hbpos
      let u' : Word A n := rows x₀ ∘ Fin.succ ∘ bpos.succAbove
      let D := {y : A // y ≠ b}
      let q₀ : A → D := collapseLetter a b hab
      have hdcard : Fintype.card D < t := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := b) (by simp)
      obtain ⟨β, houter₀⟩ := ih (Fintype.card D) hdcard D X rfl
        (fun x => q₀ ∘ rows x) (hr.map q₀)
      let I := Fin (n+1)
      let P := Equiv.Perm I
      let W := Word A (n+1)
      let Y := W × W
      let _ : MulAction P W := wordAction I A
      let R₀ : Setoid W := Setoid.ker content
      let R : Setoid Y := R₀.prod R₀ ⊔ involutionRel Prod.swap Prod.swap_swap
      let J (j : Fin (n+2)) (x : X) : Y := (rows x ∘ j.succAbove, Fin.cons (rows x j) u')
      obtain ⟨ε, hreg⟩ := hsmall
      have hW : ∃ d, Insensitive (actionFamily P W) R₀ d := by
        refine ⟨_, (hreg.transfer (A:=W)).oneWord.mono_rel ?_ |>.insensitive⟩
        intro x y hxy
        exact (word_orbit_iff x y).2 hxy
      obtain ⟨d, hW⟩ := hW
      obtain ⟨d', hp⟩ := hW.product hW
        (fun p w => content_reindex w p.symm) (fun p w => content_reindex w p.symm)
        (· * ·) (fun p q w => mul_smul p q w) (· * ·) (fun p q w => mul_smul p q w)
      have hin := hp.join (involution_insensitive (Prod.swap : Y → Y) Prod.swap_swap)
        (fun b x y h => by cases b; exact h; exact ⟨h.2,h.1⟩)
      have hfac : (fun p : X × Fin (n+2) => Quotient.mk R (J p.2 p.1)).FactorsThrough
          (fun p : X × Fin (n+2) => q₀ (rows p.1 p.2)) := by
        intro p q he
        exact Quotient.sound (split_factor rows hr x₀ bpos p.1 q.1 p.2 q.2 (collapseLetter_eq hab he))
      let : Nonempty Y := ⟨J 0 x₀⟩
      let : Nonempty (Quotient R) := ⟨Quotient.mk R (J 0 x₀)⟩
      obtain ⟨ρ,hρ⟩ := (Function.factorsThrough_iff _).1 hfac
      have hout : Insensitive (fun j x => Quotient.mk R (J j x)) ⊤ β :=
        houter₀.relabel id ρ id (fun j x => congrFun hρ (x,j)) (fun _ _ _ => trivial)
      have hcomp := hin.compose_quotient hout
      let H := ((P × P) × Bool) × Fin (n+2)
      let η (y : Y) : I ⊕ I → A := Sum.elim y.1 y.2
      let blocks (p : H) : IndexedVariableWord A (Fin (n+2)) (I ⊕ I) :=
        splitWord u' p.2 ∘ twoBlockPermutation I p.1
      let δ : ℚ := (n+2 : ℚ)/(2*(n+1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hδ' : δ ≤ 1 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
      refine ⟨_, hcomp.expand η blocks hδ hδ' (fun p => (density_reindex _ _).trans (splitWord_density u' p.2)) ?_⟩
      intro p x
      simp only [blocks, eval_reindex, eval_splitWord]
      funext pos
      rcases p with ⟨⟨⟨p₁,p₂⟩,b'⟩,j⟩
      cases b' <;> cases pos <;> rfl
  intro A X _ _ _ rows hr
  exact hmain (Fintype.card A) A X rfl rows hr

/-- The regular action of a singleton group is good, for density one. -/
theorem regularGood_of_subsingleton (G : Type*) [Group G] [Fintype G] [Subsingleton G] :
    RegularGood G :=
  ⟨1, insensitive_of_constant_name _ _ 1 (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- Fix the distinguished `none` position and permute the remaining positions. -/
def optionPermHom (I : Type*) : Equiv.Perm I →* Equiv.Perm (Option I) where
  toFun := Equiv.optionCongr
  map_one' := Equiv.optionCongr_one
  map_mul' p q := by ext (_ | i) <;> rfl

/-- The stabilizer-of-one-coordinate part of the simultaneous induction. -/
theorem symmetric_step (n : ℕ) (hsmall : RegularGood (Equiv.Perm (Fin (n+1))))
    (hcoord : CoordinateGood (n+2)) : RegularGood (Equiv.Perm (Fin (n+2))) := by
  classical
  let I := Option (Fin (n+1))
  let P := Equiv.Perm I
  let Q := Equiv.Perm (Fin (n+1))
  let φ : Q →* P := optionPermHom _
  let _ : MulAction Q P := MulAction.compHom P φ
  let R := MulAction.orbitRel Q P
  let q (p : P) : I := p.symm none
  let rep (i : I) : P := Equiv.swap i none
  have hrep (p : P) : R.r p (rep (q p)) := by
    let τ : P := p * (rep (q p))⁻¹
    have ht : τ none = none := by
      change p ((Equiv.swap (p.symm none) none).symm none) = none
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
      exact p.apply_symm_apply _
    have hm : φ (Equiv.removeNone τ) = τ := by
      change (Equiv.removeNone τ).optionCongr = τ
      rw [map_equiv_removeNone, ht]
      simp [Equiv.Perm.one_def]
    refine ⟨Equiv.removeNone τ, ?_⟩
    change φ (Equiv.removeNone τ) * rep (q p) = p
    rw [hm]
    change (p * (rep (q p))⁻¹) * rep (q p) = p
    rw [mul_assoc, inv_mul_cancel, mul_one]
  let e : Fin (n+2) ≃ I := finSuccEquiv _
  let rows (p : P) : Word I (n+2) := p.symm ∘ e
  have hr : RearrangedRows rows := by
    intro p p'
    let ep := e.trans p.symm
    let ep' := e.trans p'.symm
    exact (content_eq_iff _ _).2 ⟨ep'.trans ep.symm, by funext i; exact ep.apply_symm_apply (ep' i)⟩
  obtain ⟨β, houter⟩ := hcoord I P rows hr
  let f (i : Fin (n+2)) (p : P) : P := Equiv.swap (e i) none * p
  have hq (i : Fin (n+2)) (p : P) : q (f i p) = rows p i := by
    change p.symm ((Equiv.swap (e i) none).symm none) = p.symm (e i)
    simp [Equiv.symm_swap]
  have houter' : OneWordInsensitive (fun i p => q (f i p)) ⊤ β :=
    houter.oneWord.relabel id id id (fun i x => hq i x) (fun _ _ _ => trivial)
  obtain ⟨ε,hreg⟩ := hsmall
  have hin := hreg.transfer (A := P)
  have hc := hin.compose q rep hrep houter'
  have hp : OneWordInsensitive (fun p x : P => p*x) ⊤ _ :=
    hc.oneWord.mono_family (fun u => ⟨φ u.1 * Equiv.swap (e u.2) none, by funext x; exact mul_assoc _ _ _⟩)
  let em := e.permCongrHom.symm
  exact ⟨_, (hp.relabel (family' := fun g x : Equiv.Perm (Fin (n+2)) => g*x) em.symm em em (fun p x => by
    rw [map_mul, em.apply_symm_apply]) (fun _ _ _ => trivial)).insensitive⟩

/-- Simultaneous induction: coordinate projections (A) and symmetric groups (B). -/
theorem coordinate_and_symmetric (n : ℕ) :
    CoordinateGood (n+1) ∧ RegularGood (Equiv.Perm (Fin (n+1))) := by
  induction n with
  | zero =>
      let : Subsingleton (Fin (0+1)) := ⟨fun a b => Fin.ext (by omega)⟩
      let : Subsingleton (Equiv.Perm (Fin (0+1))) := ⟨fun p q => Equiv.ext (fun _ => Subsingleton.elim _ _)⟩
      constructor
      · intro A X _ _ _ rows hr
        refine ⟨1, insensitive_of_constant_name _ _ 0 (fun x y _ => ?_)⟩
        obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 (hr x y)
        have h : p 0 = 0 := Subsingleton.elim _ _
        simpa only [Function.comp_apply,h] using congrFun hp 0
      · exact regularGood_of_subsingleton _
  | succ n ih =>
      have hA := coordinate_step n ih.2
      exact ⟨hA, symmetric_step n ih.2 hA⟩

/-- Coordinate projections of rearranged rows are good, in arbitrary universes. -/
theorem coordinate_good {A X I : Type*} [Fintype A] [Fintype X] [Fintype I]
    [Nonempty X] [Nonempty I] (rows : X → I → A) (hr : RearrangedRows rows) :
    Good (fun j : I => fun x => rows x j) := by
  classical
  let eA := Fintype.equivFin A
  let eX := Fintype.equivFin X
  let eI := Fintype.equivFin I
  have hpos : Fintype.card I ≠ 0 := Fintype.card_pos.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let e : I ≃ Fin (n+1) := eI.trans (finCongr hn)
  let r (x : Fin (Fintype.card X)) : Word (Fin (Fintype.card A)) (n+1) :=
    eA ∘ rows (eX.symm x) ∘ e.symm
  have hrow : RearrangedRows r := by
    intro x y
    change content ((eA ∘ rows (eX.symm x)) ∘ e.symm) = content ((eA ∘ rows (eX.symm y)) ∘ e.symm)
    rw [content_reindex, content_reindex]
    exact (hr.map eA) _ _
  have : Nonempty (Fin (Fintype.card X)) := ⟨eX (Classical.choice inferInstance)⟩
  obtain ⟨ε,h⟩ := (coordinate_and_symmetric n).1 _ _ r hrow
  refine ⟨ε, h.relabel eX eA.symm e.symm ?_ (fun _ _ _ => trivial)⟩
  intro i x
  simp [r, Function.comp_def]

/-- The rearrangement class of a fixed word, exactly as in the manuscript. -/
abbrev RearrangementClass {A : Type*} {n : ℕ} (u : Word A n) :=
  {z : Word A n // content z = content u}

/-- Each coordinate of a rearrangement belongs to the range of the original word. -/
def rearrangementProjection {A : Type*} {n : ℕ} (u : Word A n) (j : Fin n)
    (z : RearrangementClass u) : Set.range u :=
  ⟨z.val j, by
    obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 z.property.symm
    exact ⟨p j, congrFun hp j⟩⟩

/-- Exact version of assertion (A): the alphabet is the range of the word. -/
theorem rearrangementProjections_good {A : Type*} [Fintype A] {n : ℕ}
    (hn : 0 < n) (u : Word A n) : Good (rearrangementProjection u) := by
  classical
  let : Fintype (RearrangementClass u) := Fintype.ofFinite _
  let : Fintype (Set.range u) := Fintype.ofFinite _
  let : Nonempty (RearrangementClass u) := ⟨⟨u,rfl⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply coordinate_good (fun z i => rearrangementProjection u i z)
  intro x y
  obtain ⟨p,hp⟩ := (content_eq_iff _ _).1 (x.property.trans y.property.symm)
  exact (content_eq_iff _ _).2 ⟨p, funext fun i => Subtype.ext (congrFun hp i)⟩

/-- Exact version of assertion (B) for mathlib's symmetric groups. -/
theorem symmetric_good {n : ℕ} (hn : 0 < n) : RegularGood (Equiv.Perm (Fin n)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (coordinate_and_symmetric m).2

/-- Corollary `cor:positive` for every finite mathlib group. The rows are
the right translates of an enumeration, so the coordinate maps are exactly
the left regular action maps. -/
theorem regular_good (G : Type*) [Group G] [Fintype G] : RegularGood G := by
  let rows (x : G) (i : G) := i*x
  have hr : RearrangedRows rows := by
    intro x y
    have h : rows x = id ∘ Equiv.mulRight x := rfl
    rw [h, content_reindex]
    rw [show rows y = id ∘ Equiv.mulRight y from rfl, content_reindex]
  exact coordinate_good rows hr

/-- Every finite action is good on its actual orbit relation. -/
theorem good_action (G A : Type*) [Group G] [Fintype G] [Fintype A] [MulAction G A] :
    GoodAction G A := by
  obtain ⟨ε,h⟩ := regular_good G
  exact ⟨_, h.transfer⟩

end Equipartitions
