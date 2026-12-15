module

public import Equipartitions.Partite
public import Mathlib.Combinatorics.HalesJewett

/-! # Finite dual Ramsey via one combinatorial line per new level

Induct on the number of classes. Stabilize the color on each possible
first occurrence of the last class. A line makes older levels insensitive to
one new choice, while induction handles the new level itself.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions
/-- Each label occurs, with first occurrences in increasing order. -/
def Rigid {n k : ℕ} (f : Fin n → Fin k) : Prop :=
  Function.Surjective f ∧ ∀ i j, i < j → ∀ x, f x = j → ∃ y < x, f y = i

theorem Rigid.comp {n m k : ℕ} {f : Fin m → Fin k} {g : Fin n → Fin m}
    (hf : Rigid f) (hg : Rigid g) : Rigid (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun i j h x hx => ?_⟩
  obtain ⟨a,ha,hi⟩ := hf.2 i j h (g x) hx
  obtain ⟨b,hb,he⟩ := hg.2 a (g x) ha x rfl
  exact ⟨b,hb,by simp [he,hi]⟩

/-- The finite dual Ramsey theorem in class-map form (Fact 1). -/
def FiniteDualRamsey : Prop :=
  ∀ k D : ℕ, 0 < k → k ≤ D → ∀ C : Type, [Fintype C] → [Nonempty C] →
    ∃ d : ℕ, D ≤ d ∧ ∀ χ : Word (Fin k) d → C, ∃ E : Word (Fin D) d,
      Rigid E ∧ ∀ f g : Fin D → Fin k, Rigid f → Rigid g → χ (f ∘ E) = χ (g ∘ E)

namespace Dual

variable {b d k r : ℕ}

private def cat {A : Type} {n m : ℕ} (u : Fin n → A) (v : Fin m → A) : Fin (n+m) → A :=
  Fin.addCases (motive:=fun _ => A) u v

private def push {A : Type} {n : ℕ} (f : Fin n → A) (a : A) : Fin (n+1) → A :=
  Fin.snoc (α:=fun _ => A) f a

@[simp] private theorem push_old {A : Type} {n : ℕ} (f : Fin n → A) (a : A) (i : Fin n) :
    push f a i.castSucc = f i := Fin.snoc_castSucc _ _ _
@[simp] private theorem push_new {A : Type} {n : ℕ} (f : Fin n → A) (a : A) :
    push f a (Fin.last n) = a := Fin.snoc_last _ _

/-- Adjoining a suffix with one new class preserves the first-occurrence order. -/
private theorem append_rigid {n : ℕ} {u : Fin d → Fin b} (hu : Rigid u)
    (v : Fin n → Fin (b+1)) (h : ∃ x, v x = Fin.last b) :
    Rigid (cat (Fin.castSucc ∘ u) v) := by
  constructor
  · intro j
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨x,hx⟩ := h
      exact ⟨Fin.natAdd d x,by simp [cat,hx]⟩
    | cast j =>
      obtain ⟨x,hx⟩ := hu.1 j
      exact ⟨Fin.castAdd n x,by simp [cat,hx]⟩
  intro i j hij x hx
  induction x using Fin.addCases with
  | left x =>
    simp [cat] at hx
    subst j
    have hi : i ≠ Fin.last b := Fin.lt_last_iff_ne_last.mp (hij.trans (Fin.castSucc_lt_last _))
    obtain ⟨y,hy,he⟩ := hu.2 (i.castPred hi) (u x)
      (Fin.castSucc_lt_castSucc_iff.mp (by rw [Fin.castSucc_castPred]; exact hij)) x rfl
    exact ⟨Fin.castAdd n y,hy,by simp [cat,he]⟩
  | right x =>
    have hi : i ≠ Fin.last b := Fin.lt_last_iff_ne_last.mp (hij.trans_le (Fin.le_last _))
    obtain ⟨y,hy⟩ := hu.1 (i.castPred hi)
    exact ⟨Fin.castAdd n y,show y.val < d + x.val by omega,by simp [cat,hy]⟩

private def extend (u : Fin d → Fin b) : Fin (d+1) → Fin (b+1) :=
  push (Fin.castSucc ∘ u) (Fin.last b)

private theorem extend_rigid {u : Fin d → Fin b} (hu : Rigid u) : Rigid (extend u) := by
  have he : extend u = cat (Fin.castSucc ∘ u) (fun _ : Fin 1 => Fin.last b) := by
    funext x
    induction x using Fin.addCases with
    | left i =>
      change extend u i.castSucc = _
      simp [extend,cat]
    | right i =>
      have : Fin.natAdd d i = Fin.last d := Fin.ext (by simp [show i = 0 from Subsingleton.elim _ _])
      rw [this]
      change extend u (Fin.last d) = cat _ _ (Fin.natAdd d (0 : Fin 1))
      simp [extend,cat]
  rw [he]
  exact append_rigid hu _ ⟨0,rfl⟩

private def First (f : Fin b → Fin (k+1)) (i : Fin b) : Prop :=
  f i = Fin.last k ∧ ∀ j, j < i → f j ≠ Fin.last k

private theorem drop_old {f : Fin (b+1) → Fin (k+1)} (hf : Rigid f)
    {i : Fin b} (hi : First f i.castSucc) :
    Rigid (f ∘ Fin.castSucc) ∧ First (f ∘ Fin.castSucc) i := by
  refine ⟨⟨?_,?_⟩,hi.1,fun j h => hi.2 j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)⟩
  · intro a
    rcases (Fin.le_last a).eq_or_lt with h|h
    · exact ⟨i,hi.1.trans h.symm⟩
    obtain ⟨x,hx,he⟩ := hf.2 a _ h _ hi.1
    have hn := Fin.lt_last_iff_ne_last.mp (hx.trans (Fin.castSucc_lt_last _))
    exact ⟨x.castPred hn,by simp [he]⟩
  · intro a c h x he
    obtain ⟨y,hy,ha⟩ := hf.2 a c h x.castSucc he
    have hn := Fin.lt_last_iff_ne_last.mp (hy.trans (Fin.castSucc_lt_last _))
    exact ⟨y.castPred hn,hy,by simp [ha]⟩

private theorem drop_new {f : Fin (b+1) → Fin (k+1)} (hf : Rigid f)
    (hi : First f (Fin.last b)) :
    ∃ g : Fin b → Fin k, Rigid g ∧ f = extend g := by
  let g (i : Fin b) := (f i.castSucc).castPred (hi.2 _ (Fin.castSucc_lt_last i))
  have hg (i : Fin b) : (g i).castSucc = f i.castSucc := Fin.castSucc_castPred _ _
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro a
    obtain ⟨x,hx,he⟩ := hf.2 _ _ (Fin.castSucc_lt_last a) _ hi.1
    exact ⟨x.castPred (Fin.lt_last_iff_ne_last.mp hx),
      Fin.castSucc_inj.mp (by rw [hg, Fin.castSucc_castPred, he])⟩
  · intro a c h x he
    obtain ⟨y,hy,ha⟩ := hf.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr h) x.castSucc
      ((hg x).symm.trans (congrArg Fin.castSucc he))
    have hn := Fin.lt_last_iff_ne_last.mp (hy.trans (Fin.castSucc_lt_last _))
    exact ⟨y.castPred hn,hy,Fin.castSucc_inj.mp (by rw [hg,Fin.castSucc_castPred,ha])⟩
  · funext i
    induction i using Fin.lastCases with
    | last => simp [hi.1, extend]
    | cast j => simp [extend,hg]

/-- Use a line over *old labels*, with a color coordinate for every possible
prefix. Once the prefix is onto, every choice for the new label is invisible. -/
private theorem insensitive_last (d k : ℕ) (C : Type) [Fintype C] :
    ∃ n, d ≤ n ∧ ∀ χ : (Fin n → Fin k) → C, ∃ E : Fin n → Fin (d+1),
      Rigid E ∧ ∀ f : Fin d → Fin k, Function.Surjective f → ∀ a b,
        χ (push f a ∘ E) = χ (push f b ∘ E) := by
  classical
  obtain ⟨I,_,H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin d) ((Fin d → Fin k) → C)
  let e := (Fintype.equivFin I).symm
  refine ⟨d + Fintype.card I, Nat.le_add_right _ _, fun χ => ?_⟩
  let color (u : I → Fin d) (f : Fin d → Fin k) := χ (cat f (f ∘ u ∘ e))
  obtain ⟨l,c,hc⟩ := H color
  let v (i : Fin (Fintype.card I)) :=
    ((l.idxFun (e i)).map Fin.castSucc).getD (Fin.last d)
  let E := cat (Fin.castSucc ∘ id) v
  refine ⟨E,append_rigid (u:=id) ⟨Function.surjective_id,?_⟩ v ?_,?_⟩
  · intro i j h x hx; exact ⟨i, by change x = j at hx; subst x; exact h,rfl⟩
  · obtain ⟨i,hi⟩ := l.proper
    exact ⟨e.symm i,by simp [v,hi]⟩
  intro f hf a b
  have key (z : Fin k) : χ (push f z ∘ E) = c f := by
    obtain ⟨x,rfl⟩ := hf z
    have eq : push f (f x) ∘ E = cat f (f ∘ l x ∘ e) := by
      funext i
      induction i using Fin.addCases with
      | left i => simp [E,cat]
      | right i =>
        simp only [Function.comp_apply,E,cat,Fin.addCases_right,v,Combinatorics.Line.apply_def]
        cases h : l.idxFun (e i) <;> simp
    rw [eq]
    exact congrFun (hc x) f
  exact (key a).trans (key b).symm

private def Arrow (k D : ℕ) (C : Type) : Prop :=
  ∃ d : ℕ, D ≤ d ∧ ∀ χ : Word (Fin k) d → C, ∃ E : Word (Fin D) d,
    Rigid E ∧ ∀ f g : Fin D → Fin k, Rigid f → Rigid g → χ (f ∘ E) = χ (g ∘ E)

/-- Stabilize one more first occurrence. The earlier ones are preserved
by insensitivity, and the newest one is handled by the smaller alphabet. -/
private theorem levels (k : ℕ) (C : Type) [Fintype C] [Nonempty C]
    (prev : ∀ b, k ≤ b → Arrow k b C) (t : ℕ) :
    ∃ n, k+t ≤ n ∧ ∀ χ : Word (Fin (k+1)) n → C,
      ∃ E : Fin n → Fin (k+t), Rigid E ∧ ∃ c : Fin (k+t) → C,
      ∀ i : Fin (k+t), k ≤ i.val → ∀ f : Fin (k+t) → Fin (k+1),
        Rigid f → First f i → χ (f ∘ E) = c i := by
  classical
  induction t with
  | zero =>
    refine ⟨k,le_rfl,fun _ => ⟨id,⟨Function.surjective_id,?_⟩,fun _ => Classical.arbitrary C,?_⟩⟩
    · intro i j h x hx; exact ⟨i,by change x = j at hx; subst x; exact h,rfl⟩
    intro i hi; omega
  | succ t ih =>
    obtain ⟨b,hb,B⟩ := ih
    obtain ⟨d,hd,D⟩ := prev b (by omega)
    obtain ⟨N,hN,L⟩ := insensitive_last d (k+1) C
    -- Obtain the size bound from surjectivity (the line is nonempty).
    have hn : k + (t+1) ≤ N := by
      obtain ⟨p,hp,_⟩ := L (fun _ => Classical.arbitrary C)
      have := Fintype.card_le_of_surjective p hp.1
      simp only [Fintype.card_fin] at this
      omega
    refine ⟨N,hn,fun χ => ?_⟩
    obtain ⟨p,hp,ins⟩ := L χ
    obtain ⟨q,hq,new⟩ := D (fun u => χ (extend u ∘ p))
    obtain ⟨w,hw,c,old⟩ := B (fun u => χ (push (u ∘ q) (Fin.last k) ∘ p))
    let E := extend (w ∘ q) ∘ p
    have hE : Rigid E := (extend_rigid (hw.comp hq)).comp hp
    let T (f : Fin (k+t+1) → Fin (k+1)) :=
      Rigid f ∧ First f (Fin.last (k+t))
    let col := if h : ∃ f, T f then χ (h.choose ∘ E) else Classical.arbitrary C
    refine ⟨E,hE,push c col,?_⟩
    change ∀ i : Fin (k+t+1), _ 
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro _ f hf hlast
      have ex : ∃ f, T f := ⟨f,hf,hlast⟩
      change χ (f ∘ E) = push c col (Fin.last (k+t))
      rw [push_new,show col = χ (ex.choose ∘ E) by unfold col; rw [dite_eq_left ex]]
      have pair (u : Fin (k+t+1) → Fin (k+1)) (h : T u) :
          ∃ a : Fin b → Fin k, Rigid a ∧ u ∘ E = extend (a ∘ q) ∘ p := by
        obtain ⟨g,hg,rfl⟩ := drop_new h.1 h.2
        refine ⟨g ∘ w,hg.comp hw,?_⟩
        funext x
        simp only [E,Function.comp_apply]
        induction p x using Fin.lastCases <;> simp [extend]
      obtain ⟨a,ha,ea⟩ := pair f ⟨hf,hlast⟩
      obtain ⟨b',hb',eb⟩ := pair _ ex.choose_spec
      rw [ea,eb]
      exact new a b' ha hb'
    | cast j =>
      intro hj f hf hi
      obtain ⟨hu,first⟩ := drop_old hf hi
      let u := f ∘ Fin.castSucc
      have eq : f ∘ E = push (u ∘ w ∘ q) (f (Fin.last _)) ∘ p := by
        funext x
        simp only [E,Function.comp_apply]
        induction p x using Fin.lastCases <;> simp [extend,u]
      rw [push_old,eq,ins _ (hu.1.comp (hw.1.comp hq.1)) _ (Fin.last k)]
      exact old j hj u hu first

private theorem many (D : ℕ) {C : Type} [Fintype C]
    {t : ℕ} (ht : Fintype.card C * D < t) (f : Fin t → C) :
    ∃ c : C, ∃ e : Fin D ↪o Fin t, ∀ i, f (e i) = c := by
  classical
  let S (c : C) := Finset.univ.filter (fun i => f i = c)
  have ex : ∃ c, D ≤ (S c).card := by
    by_contra! h
    have low : (∑ c, (S c).card) ≤ ∑ _c : C, D :=
      Finset.sum_le_sum (fun c _ => (h c).le)
    have hsum := Finset.sum_fiberwise Finset.univ f (fun _ => (1:ℕ))
    simp [S] at hsum low
    omega
  obtain ⟨c,hc⟩ := ex
  obtain ⟨s,hs,sz⟩ := Finset.exists_subset_card_eq hc
  exact ⟨c,s.orderEmbOfFin sz,fun i =>
    (Finset.mem_filter.mp (hs (s.orderEmbOfFin_mem sz i))).2⟩

private theorem select (k D : ℕ) (hk : 0 < k) (hle : k+1 ≤ D)
    (C : Type) [Fintype C] [Nonempty C] (prev : ∀ b, k ≤ b → Arrow k b C) :
    Arrow (k+1) D C := by
  classical
  let t := Fintype.card C * D + 1
  obtain ⟨n,hn,H⟩ := levels k C prev t
  have dt : D ≤ t := (show D ≤ Fintype.card C * D by
    simpa using Nat.mul_le_mul_right D (Fintype.card_pos (α:=C))).trans (Nat.le_succ _)
  let : NeZero D := ⟨by omega⟩
  refine ⟨n,by omega,fun χ => ?_⟩
  obtain ⟨E,hE,c,hc⟩ := H χ
  obtain ⟨a,e,he⟩ := many D (Nat.lt_succ_self (Fintype.card C * D))
    (fun i => c (Fin.natAdd k i))
  let p (i : Fin D) := Fin.natAdd k (e i)
  have ord : StrictMono p := fun _ _ h => (Fin.natAdd_lt_natAdd_iff k).mpr (e.strictMono h)
  let q (j : Fin (k+t)) : Fin D := if h : ∃ i, p i = j then h.choose else 0
  have hq (i : Fin D) : q (p i) = i := by
    have hh : ∃ j, p j = p i := ⟨i,rfl⟩
    unfold q
    rw [dite_eq_left hh]
    exact ord.injective hh.choose_spec
  have back (j) (h : q j ≠ 0) : p (q j) = j := by
    by_cases hpre : ∃ i, p i = j
    · unfold q; rw [dite_eq_left hpre]; exact hpre.choose_spec
    · exact (h (by simp [q,hpre])).elim
  have rq : Rigid q := by
    refine ⟨fun i => ⟨p i,hq i⟩,fun i j h x hx => ?_⟩
    have eq := back x (by rw [hx]; intro hj; rw [hj] at h; exact (not_lt_of_ge (Fin.zero_le _)) h)
    rw [hx] at eq
    exact ⟨p i,(ord h).trans_eq eq,hq i⟩
  refine ⟨q ∘ E,rq.comp hE,?_⟩
  have key (f : Fin D → Fin (k+1)) (hf : Rigid f) : χ (f ∘ q ∘ E) = a := by
    let u := f ∘ q
    have hu := hf.comp rq
    have ex := hu.1 (Fin.last k)
    let x := Fin.find (fun i => u i = Fin.last k) ex
    have hx : First u x := ⟨Fin.find_spec ex,fun _ h => Fin.find_min ex h⟩
    have ne : q x ≠ 0 := by
      obtain ⟨j,hj,_⟩ := hf.2 ⟨0,by omega⟩ (Fin.last k) hk (q x) hx.1
      intro hh; rw [hh] at hj; exact (not_lt_of_ge (Fin.zero_le _)) hj
    have large : k ≤ x.val := by
      have hh := congrArg Fin.val (back x ne)
      simp [p] at hh
      omega
    exact (hc x large u hu hx).trans ((congrArg c (back x ne)).symm.trans (he (q x)))
  exact fun f g hf hg => (key f hf).trans (key g hg).symm

end Dual

/-- Finite dual Ramsey theorem (Fact 1), with no external premise. -/
theorem finiteDualRamsey : FiniteDualRamsey := by
  intro k
  induction k with
  | zero => intro D hk; omega
  | succ k ih =>
    intro D _ le C _ _
    by_cases h : k = 0
    · subst k
      refine ⟨D,le_rfl,fun _ => ⟨id,⟨Function.surjective_id,?_⟩,?_⟩⟩
      · intro i j h x hx; exact ⟨i,by change x = j at hx; subst x; exact h,rfl⟩
      intro f g _ _; rw [show f = g from funext fun i => Fin.ext (by omega)]
    exact Dual.select k D (by omega) le C (fun b hb => ih b (by omega) hb C)

end Equipartitions
