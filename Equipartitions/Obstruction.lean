/-
Copyright (c) 2026 Equipartitions contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Equipartitions.Partitions.Rigid
public import Equipartitions.Partitions.Uniform
public import Mathlib.Data.ZMod.Basic

/-! # The three-colour obstruction to dyadic witness lengths -/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace Equipartitions
namespace Dyadic
open scoped BigOperators

abbrev Triple (A : Type) := A × A × A

def distinct {A : Type} [DecidableEq A] (p : Triple A) : Bool :=
  p.1 != p.2.1 && p.1 != p.2.2 && p.2.1 != p.2.2

def pairings : Finset (Triple (Fin 5)) :=
  Finset.univ.filter fun p => distinct p

def merger (p : Triple (Fin 5)) (i : Fin 8) : Fin 4 :=
  if i.val = 0 ∨ i.val = p.1.val + 3 then 0
  else if i.val = 1 ∨ i.val = p.2.1.val + 3 then 1
  else if i.val = 2 ∨ i.val = p.2.2.val + 3 then 2
  else 3

def paired (f : Fin 8 → Fin 4) (q : Triple (Fin 8)) : Bool :=
  f q.1 == 0 && f q.2.1 == 1 && f q.2.2 == 2

def late (q : Triple (Fin 8)) : Bool :=
  decide (3 ≤ q.1.val ∧ 3 ≤ q.2.1.val ∧ 3 ≤ q.2.2.val) && distinct q

private theorem pairing_card : pairings.card = 60 := by decide

private theorem merger_fibres (p : Triple (Fin 5)) (hp : p ∈ pairings) (a : Fin 4) :
    content (merger p) a = 2 := by
  classical
  unfold content
  rw [count_eq_sum]
  have H : ∀ p : Triple (Fin 5), distinct p = true →
      ∀ a : Fin 4, (∑ i : Fin 8, if merger p i = a then 1 else 0) = (2:ℕ) := by
    decide
  exact H p (Finset.mem_filter.mp hp).2 a

private theorem merger_rigid (p : Triple (Fin 5)) (hp : p ∈ pairings) :
    Rigid (merger p) := by
  have H : ∀ p : Triple (Fin 5), distinct p = true →
      (∀ a : Fin 4, ∃ i : Fin 8, merger p i = a) ∧
      (∀ i j : Fin 4, i < j → ∀ x : Fin 8, merger p x = j →
        ∃ y : Fin 8, y < x ∧ merger p y = i) := by
    decide
  exact H p (Finset.mem_filter.mp hp).2

/-- The only surviving terms modulo three are triples in three different
late classes. This finite calculation is reduced by the kernel. -/
private theorem multiplicity (q : Triple (Fin 8)) :
    ((pairings.filter fun p => paired (merger p) q).card : ZMod 3) =
       if late q then 1 else 0 := by
  have H : ∀ q : Triple (Fin 8), (pairings.filter fun p => paired (merger p) q).card % 3 =
      if late q then 1 else 0 := by
    decide
  have h := H q
  rw [← ZMod.natCast_mod, h]
  split <;> simp_all

/-- Strictly ordered triples, by a chosen key. -/
def increasing {A : Type} {n : ℕ} (f : A → Fin n) (p : Triple A) : Prop :=
  f p.1 < f p.2.1 ∧ f p.2.1 < f p.2.2

instance {A : Type} {n : ℕ} (f : A → Fin n) (p : Triple A) :
    Decidable (increasing f p) := inferInstanceAs (Decidable (_ ∧ _))

def differentKeys {A : Type} {n : ℕ} (f : A → Fin n) (p : Triple A) : Prop :=
  f p.1 ≠ f p.2.1 ∧ f p.1 ≠ f p.2.2 ∧ f p.2.1 ≠ f p.2.2

def lateKeys {A : Type} (f : A → Fin 8) (p : Triple A) : Prop :=
  (3 ≤ (f p.1).val ∧ 3 ≤ (f p.2.1).val ∧ 3 ≤ (f p.2.2).val) ∧ differentKeys f p

instance {A : Type} (f : A → Fin 8) (p : Triple A) : Decidable (lateKeys f p) := by
  unfold lateKeys differentKeys
  infer_instance

private theorem late_iff {A : Type} (f : A → Fin 8) (p : Triple A) :
    late (f p.1,f p.2.1,f p.2.2) = true ↔ lateKeys f p := by
  simp [late,distinct,lateKeys,differentKeys,and_assoc]

def sortKey {A : Type} {n : ℕ} (f : A → Fin n) (p : Triple A) : Triple A :=
  let (a,b,c) := p
  if f a < f b then
    if f b < f c then (a,b,c) else if f a < f c then (a,c,b) else (c,a,b)
  else if f a < f c then (b,a,c) else if f b < f c then (b,c,a) else (c,b,a)

private theorem sort_increasing {A : Type} {n : ℕ} (f : A → Fin n) (p : Triple A)
    (h : differentKeys f p) : increasing f (sortKey f p) := by
  rcases p with ⟨a,b,c⟩
  simp only [differentKeys] at h
  unfold sortKey increasing
  dsimp only
  split <;> split
  all_goals try split
  all_goals simp_all <;> omega

def entries {A : Type} [DecidableEq A] (p : Triple A) : Finset A :=
  {p.1,p.2.1,p.2.2}

private theorem sort_entries {A : Type} [DecidableEq A] {n : ℕ} (f : A → Fin n) (p : Triple A) :
    entries (sortKey f p) = entries p := by
  rcases p with ⟨a,b,c⟩
  unfold sortKey
  dsimp only
  split <;> split
  all_goals try split
  all_goals ext x; simp [entries,or_comm,or_left_comm]

private theorem sort_late {A : Type} {n : ℕ} (f : A → Fin n) (g : A → Fin 8) (p : Triple A)
    (h : lateKeys g p) : lateKeys g (sortKey f p) := by
  rcases p with ⟨a,b,c⟩
  unfold sortKey
  dsimp only
  split <;> split
  all_goals try split
  all_goals simp_all [lateKeys,differentKeys,ne_comm]

private theorem sorted_unique {A : Type} [DecidableEq A] {n : ℕ} (f : A → Fin n)
    (p q : Triple A) (hp : increasing f p) (hq : increasing f q)
    (he : entries p = entries q) : p = q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  simp only [increasing] at hp hq
  have ha : a = x ∨ a = y ∨ a = z := by
    have H : a ∈ entries (a,b,c) := by simp [entries]
    rw [he] at H
    simpa [entries] using H
  have hx : x = a ∨ x = b ∨ x = c := by
    have H : x ∈ entries (x,y,z) := by simp [entries]
    rw [← he] at H
    simpa [entries] using H
  have hax : a = x := by
    rcases ha with h|h|h <;> rcases hx with h'|h'|h'
    all_goals first | exact h | exact h'.symm | (simp_all; omega)
  have hc : c = x ∨ c = y ∨ c = z := by
    have H : c ∈ entries (a,b,c) := by simp [entries]
    rw [he] at H
    simpa [entries] using H
  have hz : z = a ∨ z = b ∨ z = c := by
    have H : z ∈ entries (x,y,z) := by simp [entries]
    rw [← he] at H
    simpa [entries] using H
  have hcz : c = z := by
    rcases hc with h|h|h <;> rcases hz with h'|h'|h'
    all_goals first | exact h | exact h'.symm | (simp_all <;> omega)
  have hb : b = x ∨ b = y ∨ b = z := by
    have H : b ∈ entries (a,b,c) := by simp [entries]
    rw [he] at H
    simpa [entries] using H
  have hby : b = y := by
    rcases hb with h|h|h
    all_goals first | exact h | simp_all
  simp [hax,hby,hcz]

private theorem different_of_increasing {A : Type} {n : ℕ} (f : A → Fin n) (p : Triple A)
    (h : increasing f p) : differentKeys f p := by
  unfold increasing at h
  exact ⟨h.1.ne,(h.1.trans h.2).ne,h.2.ne⟩

private theorem positions_different {n : ℕ} (P : Fin n → Fin 8) (p : Triple (Fin n))
    (h : differentKeys P p) : differentKeys id p := by
  unfold differentKeys at *
  exact ⟨fun h' => h.1 (congrArg P h'),fun h' => h.2.1 (congrArg P h'),fun h' => h.2.2 (congrArg P h')⟩

/-- Sorting by label and sorting by position are inverse bijections on
the triples in three distinct late classes. -/
private def tripleEquiv {n : ℕ} (P : Fin n → Fin 8) :
    {p : Triple (Fin n) // increasing id p ∧ lateKeys P p} ≃
    {p : Triple (Fin n) // increasing P p ∧ lateKeys P p} where
  toFun p := ⟨sortKey P p,sort_increasing P p.val p.2.2.2,sort_late P P p.val p.2.2⟩
  invFun p := ⟨sortKey id p,sort_increasing id p.val (positions_different P p.val p.2.2.2),sort_late id P p.val p.2.2⟩
  left_inv p := by
    apply Subtype.ext
    apply sorted_unique id _ _ (sort_increasing id _ (positions_different P _ (sort_late P P p.val p.2.2).2)) p.2.1
    rw [sort_entries,sort_entries]
  right_inv p := by
    apply Subtype.ext
    apply sorted_unique P _ _ (sort_increasing P _ (sort_late id P p.val p.2.2).2) p.2.1
    rw [sort_entries,sort_entries]

abbrev Labels := {q : Triple (Fin 8) // increasing id q ∧ 3 ≤ q.1.val}

private theorem labels_card : Nat.card Labels = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide

private def fibreEquiv {n : ℕ} (P : Fin n → Fin 8) :
    {p : Triple (Fin n) // increasing P p ∧ lateKeys P p} ≃
      (Σ q : Labels, {i // P i = q.val.1} × {i // P i = q.val.2.1} × {i // P i = q.val.2.2}) where
  toFun p := ⟨⟨(P p.val.1,P p.val.2.1,P p.val.2.2),p.2.1,p.2.2.1.1⟩,
    ⟨p.val.1,rfl⟩,⟨p.val.2.1,rfl⟩,⟨p.val.2.2,rfl⟩⟩
  invFun q := by
    rcases q with ⟨⟨⟨a,b,c⟩,h,h3⟩,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
    have h' : increasing P (i,j,k) := by simpa [increasing,hi,hj,hk] using h
    refine ⟨(i,j,k),h',⟨?_,different_of_increasing P _ h'⟩⟩
    change P i = a at hi
    change P j = b at hj
    change P k = c at hk
    simp only [hi,hj,hk]
    change a < b ∧ b < c at h
    change 3 ≤ a.val at h3
    exact ⟨h3,by omega,by omega⟩
  left_inv p := by rfl
  right_inv q := by
    rcases q with ⟨⟨⟨a,b,c⟩,h,h3⟩,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
    change P i = a at hi
    change P j = b at hj
    change P k = c at hk
    subst a; subst b; subst c; rfl

private theorem late_triples {n r : ℕ} (P : Fin n → Fin 8)
    (hP : ∀ a, content P a = r) :
    count (fun p : Triple (Fin n) => increasing id p ∧ lateKeys P p) = 10*r^3 := by
  unfold count
  rw [Nat.card_congr (tripleEquiv P),Nat.card_congr (fibreEquiv P),Nat.card_sigma]
  simp only [Nat.card_prod]
  change (∑ x : Labels, content P x.val.1 * (content P x.val.2.1 * content P x.val.2.2)) = _
  simp only [hP,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [← Nat.card_eq_fintype_card,labels_card]
  ring

/-- The colour counts increasing triples in the first three classes. -/
def tripleColor {n : ℕ} (F : Word (Fin 4) n) : ZMod 3 :=
  ∑ p : Triple (Fin n), if increasing id p ∧
    F p.1 = 0 ∧ F p.2.1 = 1 ∧ F p.2.2 = 2 then 1 else 0

private theorem sum_colors {n r : ℕ} (P : Word (Fin 8) n)
    (hP : ∀ a, content P a = r) :
    ∑ p ∈ pairings, tripleColor (merger p ∘ P) = (10*r^3 : ℕ) := by
  classical
  unfold tripleColor
  rw [Finset.sum_comm]
  have per (t : Triple (Fin n)) :
      (∑ p ∈ pairings, if increasing id t ∧
        (merger p ∘ P) t.1 = 0 ∧ (merger p ∘ P) t.2.1 = 1 ∧
        (merger p ∘ P) t.2.2 = 2 then (1:ZMod 3) else 0) =
      if increasing id t ∧ lateKeys P t then 1 else 0 := by
    by_cases h : increasing id t
    · simp only [h,true_and,Function.comp_apply]
      have he (p : Triple (Fin 5)) : (merger p (P t.1) = 0 ∧
          merger p (P t.2.1) = 1 ∧ merger p (P t.2.2) = 2) ↔
          paired (merger p) (P t.1,P t.2.1,P t.2.2) = true := by simp [paired,and_assoc]
      simp_rw [he]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [multiplicity]
      simp only [late_iff]
    · simp [h]
  simp_rw [per]
  have hh := late_triples P hP
  rw [count_eq_sum] at hh
  have hh' := congrArg (fun x : ℕ => (x : ZMod 3)) hh
  simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh'

/-- ArXiv conclusion: if a homogeneous eight-class partition defeats
this specific three-colouring, the size of each class is divisible by 3. -/
theorem obstruction (r : ℕ) (P : Word (Fin 8) (8*r)) (hP : Uniform P)
    (mono : ∀ f g : Fin 8 → Fin 4, Rigid f → Rigid g →
      Uniform (f ∘ P) → Uniform (g ∘ P) → tripleColor (f ∘ P) = tripleColor (g ∘ P)) :
    3 ∣ r := by
  classical
  have hp (a : Fin 8) : content P a = r :=
    Nat.mul_left_cancel (by decide : 0 < 8) (hP.size a)
  have uniform_merge (p : Triple (Fin 5)) (h : p ∈ pairings) : Uniform (merger p ∘ P) := by
    intro a b
    rw [hP.scale 0,hP.scale 0,merger_fibres p h a,merger_fibres p h b]
  let p0 : Triple (Fin 5) := (0,1,2)
  have h0 : p0 ∈ pairings := by decide
  have same (p : Triple (Fin 5)) (h : p ∈ pairings) :
      tripleColor (merger p ∘ P) = tripleColor (merger p0 ∘ P) :=
    mono _ _ (merger_rigid p h) (merger_rigid p0 h0) (uniform_merge p h) (uniform_merge p0 h0)
  have hz : ∑ p ∈ pairings, tripleColor (merger p ∘ P) = 0 := by
    rw [Finset.sum_congr rfl same,Finset.sum_const,pairing_card]
    rw [nsmul_eq_mul]
    have h60 : ((60:ℕ):ZMod 3) = 0 := by decide
    rw [h60,zero_mul]
  rw [sum_colors P hp] at hz
  have h : (r:ZMod 3)^3 = 0 := by
    push_cast at hz
    have h10 : (10:ZMod 3) = 1 := by decide
    simpa only [h10,one_mul] using hz
  have hr : (r:ZMod 3) = 0 := by
    have H : ∀ x : ZMod 3, x^3 = 0 → x = 0 := by decide
    exact H _ h
  exact (ZMod.natCast_eq_zero_iff r 3).mp hr

/-- If every three-colouring has a monochromatic homogeneous
eight-class coarsening family at length N, then 3 divides N. -/
theorem witness_divisible (N : ℕ) (h8 : 8 ∣ N)
    (H : ∀ χ : Word (Fin 4) N → ZMod 3,
      ∃ P : Word (Fin 8) N, Rigid P ∧ Uniform P ∧
      ∀ f g : Fin 8 → Fin 4, Rigid f → Rigid g →
        Uniform (f ∘ P) → Uniform (g ∘ P) → χ (f ∘ P) = χ (g ∘ P)) :
    3 ∣ N := by
  obtain ⟨r,rfl⟩ := h8
  obtain ⟨P,_,hP,hm⟩ := H tripleColor
  exact dvd_mul_of_dvd_right (obstruction r P hP hm) 8

end Dyadic
end Equipartitions
