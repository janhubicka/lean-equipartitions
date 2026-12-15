module

public import Equipartitions.Quantitative.Positive

/-! # Quantitative transfer

After density amplification, transfer to orbits uses a fixed number of
joins. The following recurrence keeps the initial bound as a parameter.
-/

@[expose] public section
set_option autoImplicit false
namespace Equipartitions
open VariableWord

/-- At each join the outer witness is the previous one, the inner witness
uses the fixed class-wise majorant. -/
def unionBudget (B : ℕ → ℕ) (r j s : ℕ) : ℕ :=
  (fun m => m * B (innerBudget r s m))^[j] 1

theorem taggedBound_finset_sup {X F J : Type} [Nonempty X] [Fintype F] [Nonempty F]
    (family : F → X → X) (relations : J → Setoid X) (δ : J → ℚ) (B : ℕ → ℕ)
    (combine : F → F → F) (hc : ∀ f g x, family (combine f g) x = family f (family g x))
    (inv : ∀ j f x y, (relations j).r x y → (relations j).r (family f x) (family f y))
    (h : ∀ j, TaggedBound family (relations j) (δ j) B) (s : Finset J) :
    TaggedBound family (s.sup relations) (∏ j ∈ s, δ j)
      (unionBudget B (Fintype.card F+1) s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : unionBudget B (Fintype.card F+1) 0 = fun _ => 1 := by funext s; rfl
    simp only [Finset.sup_empty,Finset.prod_empty,Finset.card_empty,he]
    exact taggedBound_constant_name family ⊥ (Classical.arbitrary F)
      (fun x y hxy => congrArg (family (Classical.arbitrary F)) hxy)
  | @insert j s hj ih =>
    have hh := (h j).join ih (fun f x y hr => inv j f x y hr)
    choose name hname using (fun p : F × F => ⟨combine p.1 p.2, funext (hc p.1 p.2)⟩ :
      ∀ p : F × F, ∃ q : F, family q = fun x => family p.1 (family p.2 x))
    have he := hh.relabel id id name (fun i x => congrFun (hname i) x) (R':=relations j ⊔ s.sup relations)
      (fun _ _ h => h)
    rw [Finset.card_insert_of_notMem hj,Finset.prod_insert hj,Finset.sup_insert,mul_comm]
    have eq : unionBudget B (Fintype.card F+1) (s.card+1) =
        (fun t => unionBudget B (Fintype.card F+1) s.card t *
          B (innerBudget (Fintype.card F+1) t (unionBudget B (Fintype.card F+1) s.card t))) := by
      funext t
      simp only [unionBudget,Function.iterate_succ_apply']
    rw [eq]
    exact he

theorem TaggedBound.transfer {G A : Type} [Group G] [Fintype G]
    [Fintype A] [Nonempty A] [MulAction G A] {ε : ℚ} {B : ℕ → ℕ}
    (h : TaggedBound (fun g x : G => g*x) ⊤ ε B) :
    TaggedBound (actionFamily G A) (MulAction.orbitRel G A)
      (ε ^ Nat.card (Quotient (MulAction.orbitRel G A)))
      (unionBudget (fun s => B (extensionBudget (Fintype.card A+1) s))
        (Fintype.card G+1) (Nat.card (Quotient (MulAction.orbitRel G A)))) := by
  classical
  let R := MulAction.orbitRel G A
  let : Fintype (Quotient R) := Fintype.ofFinite _
  let M (s : ℕ) := B (extensionBudget (Fintype.card A+1) s)
  have hc (c : Quotient R) : TaggedBound (actionFamily G A) (selectedRel R {c}) ε M := by
    let x₀ : A := Quotient.out c
    let η (g : G) : A := g • x₀
    let θ (x : A) : Option G := if hx : ∃ g, x = η g then some hx.choose else none
    have ht (x : A) (g : G) (hx : θ x = some g) : x = η g := by
      unfold θ at hx
      split at hx
      · simp only [Option.some.injEq] at hx
        rw [← hx]
        exact ‹∃ g, x = η g›.choose_spec
      · contradiction
    have hsurj (x : A) (hx : Quotient.mk R x = c) : ∃ g, x = η g := by
      have hr : R.r x x₀ := Quotient.exact (hx.trans (Quotient.out_eq c).symm)
      obtain ⟨g,hg⟩ := hr
      exact ⟨g,hg.symm⟩
    refine h.extend θ η id (fun j x g hx => by rw [ht x g hx]; exact (mul_smul j g x₀).symm) ?_
    intro x y hxy
    rcases (selectedRel_iff _ _ _ _).1 hxy with rfl | ⟨hxy,hx⟩
    · exact Or.inl rfl
    have hx' : Quotient.mk R x = c := Finset.mem_singleton.mp hx
    have hy' : Quotient.mk R y = c := (Quotient.sound hxy).symm.trans hx'
    have ha := hsurj x hx'
    have hb := hsurj y hy'
    exact Or.inr ⟨_,_,dite_eq_left ha,dite_eq_left hb,trivial⟩
  have inv (c : Quotient R) (g : G) (x y : A)
      (hxy : (selectedRel R {c}).r x y) :
      (selectedRel R {c}).r (actionFamily G A g x) (actionFamily G A g y) := by
    rw [selectedRel_iff] at hxy ⊢
    rcases hxy with rfl | ⟨hxy,hx⟩
    · exact Or.inl rfl
    · have hxg : R.r (g • x) x := ⟨g,rfl⟩
      have hyg : R.r (g • y) y := ⟨g,rfl⟩
      exact Or.inr ⟨R.trans hxg (R.trans hxy (R.symm hyg)),(Quotient.sound hxg).symm ▸ hx⟩
  have hh := taggedBound_finset_sup (actionFamily G A) (fun c : Quotient R => selectedRel R {c})
    (fun _ => ε) M (· * ·) (fun g h x => mul_smul g h x) inv hc Finset.univ
  have hle : R ≤ Finset.univ.sup (fun c : Quotient R => selectedRel R {c}) := by
    intro x y hxy
    exact (Finset.le_sup (f:=fun c => selectedRel R {c}) (Finset.mem_univ (Quotient.mk R x)))
      ((selectedRel_iff _ _ _ _).2 (Or.inr ⟨hxy,by simp⟩))
  simpa only [Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card] using hh.mono_rel hle

/-- Uniform in the parameter p of a primitive-recursive family of bounds,
and in the number of joins. -/
theorem primrec_unionBudget {P : Type} [Primcodable P] {B : P → ℕ → ℕ}
    (hB : Primrec₂ B) (r : ℕ) :
    Primrec (fun p : P × ℕ × ℕ => unionBudget (B p.1) r p.2.1 p.2.2) := by
  unfold unionBudget
  have hs : Primrec (fun p : P × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  apply Primrec.nat_iterate (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
  apply Primrec.nat_mul.comp₂ Primrec₂.right
  apply hB.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
  have hh : Primrec₂ (fun (p : P × ℕ × ℕ) (m : ℕ) => (r,p.2.2,m)) :=
    Primrec₂.pair.comp₂ (Primrec₂.const r)
      (Primrec₂.pair.comp₂ (hs.comp₂ Primrec₂.left) Primrec₂.right)
  exact primrec_innerBudget.comp₂ hh

/-- The combined amplification/transfer bound. r is the number of group
symbols, a the alphabet size and q the number of orbits. -/
def orbitBudget (B : ℕ → ℕ) (r a q j s : ℕ) : ℕ :=
  unionBudget (fun t => amplifyBudget B (r+r) j (extensionBudget (a+1) t)) (r+1) q s

set_option maxHeartbeats 1000000 in
theorem primrec_orbitBudget {B : ℕ → ℕ} (hB : Primrec B) (r a q : ℕ) :
    Primrec₂ (fun j s => orbitBudget B r a q j s) := by
  have ht : Primrec (fun t => extensionBudget (a+1) t) :=
    primrec_extensionBudget.comp ((Primrec.const (a+1)).pair Primrec.id)
  have hamp : Primrec₂ (fun j t => amplifyBudget B (r+r) j (extensionBudget (a+1) t)) :=
    (primrec_amplifyBudget hB).comp₂
      (Primrec₂.pair.comp₂ (Primrec₂.const (r+r))
        (Primrec₂.pair.comp₂ Primrec₂.left (ht.comp₂ Primrec₂.right)))
  exact (primrec_unionBudget hamp (r+1)).comp₂
    (Primrec₂.pair.comp₂ Primrec₂.left (Primrec₂.pair.comp₂ (Primrec₂.const q) Primrec₂.right))

end Equipartitions
