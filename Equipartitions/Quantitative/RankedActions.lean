module

public import Equipartitions.Quantitative.Ranked

/-! # Ranked certificates for orbit operations -/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- Finite joins with one explicit composition node per join. -/
theorem ranked_finset_sup {X F J : Type} [Nonempty X] [Fintype F] [Nonempty F]
    (family : F → X → X) (relations : J → Setoid X) (δ : J → ℚ) (c : ℕ)
    (combine : F → F → F) (hc : ∀ f g x, family (combine f g) x = family f (family g x))
    (inv : ∀ j f x y, (relations j).r x y → (relations j).r (family f x) (family f y))
    (h : ∀ j, RankedExpr family (relations j) (δ j) c) (s : Finset J) :
    RankedExpr family (s.sup relations) (∏ j ∈ s, δ j) (1+s.card*(c+Fintype.card F+3)) := by
  classical
  have hinv (s : Finset J) (f : F) : s.sup relations ≤ Setoid.comap (family f) (s.sup relations) := by
    apply Finset.sup_le_iff.mpr
    intro j hj x y hxy
    exact (Finset.le_sup (f:=relations) hj) (inv j f x y hxy)
  induction s using Finset.induction_on with
  | empty =>
    simpa using ranked_constant_name family ⊥ (Classical.arbitrary F)
      (fun x y hxy => congrArg (family (Classical.arbitrary F)) hxy)
  | @insert j s hj ih =>
    have hh := ih.join (h j) (fun f x y hr => hinv s f hr)
    have he := hh.mono_family (h := family) (fun p => ⟨combine p.1 p.2, funext (hc p.1 p.2)⟩)
    rw [Finset.sup_insert,Finset.prod_insert hj,Finset.card_insert_of_notMem hj]
    rw [← sup_comm]
    apply he.mono
    rw [Nat.add_mul]
    omega

theorem ranked_union {X F : Type} [Fintype X] [Nonempty X] [Fintype F] [Nonempty F]
    (family : F → X → X) (R : Setoid X) (ε : ℚ) (b : ℕ)
    (inside : ∀ f x, R.r (family f x) x)
    (combine : F → F → F) (hcombine : ∀ f g x, family (combine f g) x = family f (family g x))
    (hc : ∀ c : Quotient R, RankedExpr family (selectedRel R {c}) ε b) :
    RankedExpr family R (ε ^ Nat.card (Quotient R)) (1+Fintype.card X*(b+Fintype.card F+3)) := by
  classical
  let : Fintype (Quotient R) := Fintype.ofFinite _
  have preserves (s : Finset (Quotient R)) (f : F) (x y : X)
      (hxy : (selectedRel R s).r x y) : (selectedRel R s).r (family f x) (family f y) := by
    rw [selectedRel_iff] at hxy ⊢
    rcases hxy with rfl | ⟨hxy,hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨R.trans (inside f x) (R.trans hxy (R.symm (inside f y))),
        (Quotient.sound (inside f x)).symm ▸ hx⟩
  have hh := ranked_finset_sup family (fun c : Quotient R => selectedRel R {c})
    (fun _ => ε) b combine hcombine (fun c => preserves {c}) hc Finset.univ
  have hle : R ≤ Finset.univ.sup (fun c : Quotient R => selectedRel R {c}) := by
    intro x y hxy
    exact (Finset.le_sup (f:=fun c => selectedRel R {c}) (Finset.mem_univ (Quotient.mk R x)))
      ((selectedRel_iff _ _ _ _).2 (Or.inr ⟨hxy,by simp⟩))
  have hcq : Fintype.card (Quotient R) ≤ Fintype.card X :=
    Fintype.card_le_of_surjective (Quotient.mk R) (fun q => ⟨Quotient.out q,Quotient.out_eq q⟩)
  have he := (hh.mono_rel hle).mono (Nat.add_le_add_left (Nat.mul_le_mul_right (b+Fintype.card F+3) (by simpa using hcq)) 1)
  simpa only [Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card] using he

/-- Transfer to any nonempty finite action, with a length certificate. -/
theorem RankedExpr.transfer {G A : Type} [Group G] [Fintype G]
    [Fintype A] [Nonempty A] [MulAction G A] {ε : ℚ} {c : ℕ}
    (h : RankedExpr (fun g x : G => g*x) ⊤ ε c) :
    RankedExpr (actionFamily G A) (MulAction.orbitRel G A)
      (ε ^ Nat.card (Quotient (MulAction.orbitRel G A)))
      (1+Fintype.card A*(c+Fintype.card A+2+Fintype.card G+3)) := by
  classical
  apply ranked_union (actionFamily G A) (MulAction.orbitRel G A) ε (c+Fintype.card A+2)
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
theorem RankedExpr.product {X Y F H : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Fintype F] [Fintype H] [Nonempty F] [Nonempty H]
    {f : F → X → X} {h : H → Y → Y} {R : Setoid X} {S : Setoid Y} {ε β : ℚ} {c d : ℕ}
    (hf : RankedExpr f R ε c) (hh : RankedExpr h S β d)
    (insideF : ∀ i x, R.r (f i x) x) (insideH : ∀ i y, S.r (h i y) y)
    (compF : F → F → F) (hcF : ∀ i j x, f (compF i j) x = f i (f j x))
    (compH : H → H → H) (hcH : ∀ i j y, h (compH i j) y = h i (h j y)) :
    RankedExpr (fun p : F × H => fun xy : X × Y => (f p.1 xy.1,h p.2 xy.2))
      (R.prod S) (β ^ Nat.card (Quotient ((⊥ : Setoid X).prod S)) *
        ε ^ Nat.card (Quotient (R.prod (⊥ : Setoid Y))))
      (1+Fintype.card (X×Y)*(d+Fintype.card (X×Y)+2+Fintype.card H+3) +
       (1+Fintype.card (X×Y)*(c+Fintype.card (X×Y)+2+Fintype.card F+3)) + Fintype.card H+3) := by
  classical
  let R' : Setoid (X × Y) := R.prod ⊥
  let S' : Setoid (X × Y) := (⊥ : Setoid X).prod S
  let f' (i : F) (xy : X × Y) := (f i xy.1,xy.2)
  let h' (i : H) (xy : X × Y) := (xy.1,h i xy.2)
  have hF : RankedExpr f' R' (ε ^ Nat.card (Quotient R'))
      (1+Fintype.card (X×Y)*(c+Fintype.card (X×Y)+2+Fintype.card F+3)) := by
    apply ranked_union f' R' ε (c+Fintype.card (X×Y)+2) (fun i xy => ⟨insideF i xy.1,rfl⟩) compF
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
  have hH : RankedExpr h' S' (β ^ Nat.card (Quotient S'))
      (1+Fintype.card (X×Y)*(d+Fintype.card (X×Y)+2+Fintype.card H+3)) := by
    apply ranked_union h' S' β (d+Fintype.card (X×Y)+2) (fun i xy => ⟨rfl,insideH i xy.2⟩) compH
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
theorem ranked_involution {X : Type} [Fintype X] [Nonempty X]
    (s : X → X) (hs : Function.Involutive s) :
    RankedExpr (involutionFamily s) (involutionRel s hs)
      ((1/2) ^ Nat.card (Quotient (involutionRel s hs))) (1+Fintype.card X*(1+Fintype.card X+2+Fintype.card Bool+3)) := by
  classical
  let R := involutionRel s hs
  apply ranked_union (involutionFamily s) R (1/2) (1+Fintype.card X+2)
    (fun b x => by cases b; exact Or.inl rfl; exact Or.inr rfl)
    binaryFamily (fun b c x => by cases b <;> cases c <;> simp [binaryFamily,involutionFamily,hs x])
  intro c
  let x₀ := Quotient.out c
  let ι (b : Bool) := involutionFamily s b x₀
  refine ranked_binary.extend_via ι ι id ?_ ?_ (fun _ _ _ => trivial)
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
