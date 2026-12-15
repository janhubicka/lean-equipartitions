module

public import Equipartitions.Quantitative.Expressions

/-! # Length certificates for orbit operations -/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- Finite joins with one explicit composition node per join. -/
theorem lengthExpr_finset_sup {X F J : Type} [Nonempty X] [Fintype F] [Nonempty F]
    (family : F → X → X) (relations : J → Setoid X) (δ : J → ℚ)
    (combine : F → F → F) (hc : ∀ f g x, family (combine f g) x = family f (family g x))
    (inv : ∀ j f x y, (relations j).r x y → (relations j).r (family f x) (family f y))
    (h : ∀ j, HasLengthExpr family (relations j) (δ j)) (s : Finset J) :
    HasLengthExpr family (s.sup relations) (∏ j ∈ s, δ j) := by
  classical
  have hinv (s : Finset J) (f : F) : s.sup relations ≤ Setoid.comap (family f) (s.sup relations) := by
    apply Finset.sup_le_iff.mpr
    intro j hj x y hxy
    exact (Finset.le_sup (f:=relations) hj) (inv j f x y hxy)
  induction s using Finset.induction_on with
  | empty =>
    simpa using lengthExpr_constant_name family ⊥ (Classical.arbitrary F)
      (fun x y hxy => congrArg (family (Classical.arbitrary F)) hxy)
  | @insert j s hj ih =>
    have hh := ih.join (h j) (fun f x y hr => hinv s f hr)
    have he := hh.mono_family (h := family) (fun p => ⟨combine p.1 p.2, funext (hc p.1 p.2)⟩)
    simpa [Finset.sup_insert,Finset.prod_insert hj,sup_comm] using he

theorem lengthExpr_union {X F : Type} [Fintype X] [Nonempty X] [Fintype F] [Nonempty F]
    (family : F → X → X) (R : Setoid X) (ε : ℚ)
    (inside : ∀ f x, R.r (family f x) x)
    (combine : F → F → F) (hcombine : ∀ f g x, family (combine f g) x = family f (family g x))
    (hc : ∀ c : Quotient R, HasLengthExpr family (selectedRel R {c}) ε) :
    HasLengthExpr family R (ε ^ Nat.card (Quotient R)) := by
  classical
  let : Fintype (Quotient R) := Fintype.ofFinite _
  have preserves (s : Finset (Quotient R)) (f : F) (x y : X)
      (hxy : (selectedRel R s).r x y) : (selectedRel R s).r (family f x) (family f y) := by
    rw [selectedRel_iff] at hxy ⊢
    rcases hxy with rfl | ⟨hxy,hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨R.trans (inside f x) (R.trans hxy (R.symm (inside f y))),
        (Quotient.sound (inside f x)).symm ▸ hx⟩
  have hh := lengthExpr_finset_sup family (fun c : Quotient R => selectedRel R {c})
    (fun _ => ε) combine hcombine (fun c => preserves {c}) hc Finset.univ
  have hle : R ≤ Finset.univ.sup (fun c : Quotient R => selectedRel R {c}) := by
    intro x y hxy
    exact (Finset.le_sup (f:=fun c => selectedRel R {c}) (Finset.mem_univ (Quotient.mk R x)))
      ((selectedRel_iff _ _ _ _).2 (Or.inr ⟨hxy,by simp⟩))
  simpa only [Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card] using hh.mono_rel hle

/-- Transfer to any nonempty finite action, with a length certificate. -/
theorem HasLengthExpr.transfer {G A : Type} [Group G] [Fintype G]
    [Fintype A] [Nonempty A] [MulAction G A] {ε : ℚ}
    (h : HasLengthExpr (fun g x : G => g*x) ⊤ ε) :
    HasLengthExpr (actionFamily G A) (MulAction.orbitRel G A)
      (ε ^ Nat.card (Quotient (MulAction.orbitRel G A))) := by
  classical
  apply lengthExpr_union (actionFamily G A) (MulAction.orbitRel G A) ε
    (fun g x => ⟨g,rfl⟩) (· * ·) (fun g h x => mul_smul g h x)
  intro c
  let x₀ : A := Quotient.out c
  let η (g : G) : A := g • x₀
  have hsurj (x : A) (hx : Quotient.mk (MulAction.orbitRel G A) x = c) : ∃ g, x = η g := by
    have hr : (MulAction.orbitRel G A).r x x₀ := Quotient.exact (hx.trans (Quotient.out_eq c).symm)
    obtain ⟨g,hg⟩ := hr
    exact ⟨g,hg.symm⟩
  refine h.extend_via η η id (fun g x => (mul_smul g x x₀).symm) ?_ (fun _ _ _ => trivial)
  intro x y hxy
  rcases (selectedRel_iff _ _ _ _).1 hxy with rfl | ⟨hxy,hx⟩
  · exact Or.inl rfl
  have hx' : Quotient.mk (MulAction.orbitRel G A) x = c := Finset.mem_singleton.mp hx
  have hy' : Quotient.mk (MulAction.orbitRel G A) y = c := (Quotient.sound hxy).symm.trans hx'
  exact Or.inr ⟨hsurj x hx',hsurj y hy'⟩

/-- Independent coordinate actions on a product. -/
theorem HasLengthExpr.product {X Y F H : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Fintype F] [Fintype H] [Nonempty F] [Nonempty H]
    {f : F → X → X} {h : H → Y → Y} {R : Setoid X} {S : Setoid Y} {ε β : ℚ}
    (hf : HasLengthExpr f R ε) (hh : HasLengthExpr h S β)
    (insideF : ∀ i x, R.r (f i x) x) (insideH : ∀ i y, S.r (h i y) y)
    (compF : F → F → F) (hcF : ∀ i j x, f (compF i j) x = f i (f j x))
    (compH : H → H → H) (hcH : ∀ i j y, h (compH i j) y = h i (h j y)) :
    HasLengthExpr (fun p : F × H => fun xy : X × Y => (f p.1 xy.1,h p.2 xy.2))
      (R.prod S) (β ^ Nat.card (Quotient ((⊥ : Setoid X).prod S)) *
        ε ^ Nat.card (Quotient (R.prod (⊥ : Setoid Y)))) := by
  classical
  let R' : Setoid (X × Y) := R.prod ⊥
  let S' : Setoid (X × Y) := (⊥ : Setoid X).prod S
  let f' (i : F) (xy : X × Y) := (f i xy.1,xy.2)
  let h' (i : H) (xy : X × Y) := (xy.1,h i xy.2)
  have hF : HasLengthExpr f' R' (ε ^ Nat.card (Quotient R')) := by
    apply lengthExpr_union f' R' ε (fun i xy => ⟨insideF i xy.1,rfl⟩) compF
      (fun i j xy => Prod.ext (hcF i j xy.1) rfl)
    intro c
    let xy₀ := Quotient.out c
    let ι (x : X) := (x,xy₀.2)
    refine hf.extend_via ι ι id (fun i x => rfl) ?_ ?_
    · intro xy zw hrel
      rcases (selectedRel_iff _ _ _ _).1 hrel with rfl | ⟨hr,hclass⟩
      · exact Or.inl rfl
      have h₀ : R'.r xy xy₀ := Quotient.exact ((Finset.mem_singleton.mp hclass).trans (Quotient.out_eq c).symm)
      exact Or.inr ⟨⟨xy.1,Prod.ext rfl h₀.2⟩,⟨zw.1,Prod.ext rfl (hr.2.symm.trans h₀.2)⟩⟩
    · intro a b hrel
      rcases (selectedRel_iff _ _ _ _).1 hrel with h | ⟨h,_⟩
      · have he : a = b := congrArg Prod.fst h; rw [he]
      · exact h.1
  have hH : HasLengthExpr h' S' (β ^ Nat.card (Quotient S')) := by
    apply lengthExpr_union h' S' β (fun i xy => ⟨rfl,insideH i xy.2⟩) compH
      (fun i j xy => Prod.ext rfl (hcH i j xy.2))
    intro c
    let xy₀ := Quotient.out c
    let ι (y : Y) := (xy₀.1,y)
    refine hh.extend_via ι ι id (fun i y => rfl) ?_ ?_
    · intro xy zw hrel
      rcases (selectedRel_iff _ _ _ _).1 hrel with rfl | ⟨hr,hclass⟩
      · exact Or.inl rfl
      have h₀ : S'.r xy xy₀ := Quotient.exact ((Finset.mem_singleton.mp hclass).trans (Quotient.out_eq c).symm)
      exact Or.inr ⟨⟨xy.2,Prod.ext h₀.1 rfl⟩,⟨zw.2,Prod.ext (hr.1.symm.trans h₀.1) rfl⟩⟩
    · intro a b hrel
      rcases (selectedRel_iff _ _ _ _).1 hrel with h | ⟨h,_⟩
      · have he : a = b := congrArg Prod.snd h; rw [he]
      · exact h.2
  have hj := hF.join hH (fun i x y hr => ⟨hr.1,congrArg (h i) hr.2⟩)
  have hle : R.prod S ≤ R' ⊔ S' := by
    intro x y hxy
    exact (R' ⊔ S').trans ((le_sup_left : R' ≤ R' ⊔ S') (show R'.r x (y.1,x.2) from ⟨hxy.1,rfl⟩))
      ((le_sup_right : S' ≤ R' ⊔ S') (show S'.r (y.1,x.2) y from ⟨rfl,hxy.2⟩))
  exact hj.mono_rel hle

/-- Involutions, including points fixed by the involution. -/
theorem lengthExpr_involution {X : Type} [Fintype X] [Nonempty X]
    (s : X → X) (hs : Function.Involutive s) :
    HasLengthExpr (involutionFamily s) (involutionRel s hs)
      ((1/2) ^ Nat.card (Quotient (involutionRel s hs))) := by
  classical
  let R := involutionRel s hs
  apply lengthExpr_union (involutionFamily s) R (1/2)
    (fun b x => by cases b; exact Or.inl rfl; exact Or.inr rfl)
    binaryFamily (fun b c x => by cases b <;> cases c <;> simp [binaryFamily,involutionFamily,hs x])
  intro c
  let x₀ := Quotient.out c
  let ι (b : Bool) := involutionFamily s b x₀
  refine lengthExpr_binary.extend_via ι ι id ?_ ?_ (fun _ _ _ => trivial)
  · intro a b
    cases a <;> cases b <;> simp [ι,binaryFamily,involutionFamily,hs x₀]
  · intro x y hxy
    rcases (selectedRel_iff _ _ _ _).1 hxy with rfl | ⟨hxy,hx⟩
    · exact Or.inl rfl
    have hx' : Quotient.mk R x = c := Finset.mem_singleton.mp hx
    have hy' : Quotient.mk R y = c := (Quotient.sound hxy).symm.trans hx'
    have he (z : X) (hz : Quotient.mk R z = c) : ∃ b, z = ι b := by
      have h : R.r z x₀ := Quotient.exact (hz.trans (Quotient.out_eq c).symm)
      rcases h with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    exact Or.inr ⟨he x hx',he y hy'⟩

end Equipartitions
