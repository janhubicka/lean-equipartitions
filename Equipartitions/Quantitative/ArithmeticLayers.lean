module

public import Equipartitions.Quantitative.Uniform

/-! # Arithmetic recursion layers

This is a syntactic bound on unbounded recursion over elementary numerical
operations, not a new definition of the Grzegorczyk hierarchy. Level zero
has elementary arithmetic and composition; a higher level also permits
recursion with data at the preceding level. Standard hierarchy closure
facts identify the resulting level-two numerical functions as belonging
to G⁵. Those external closure facts are not formalized here.
-/
@[expose] public section
set_option autoImplicit false
namespace Equipartitions

inductive ArithmeticLayer : ℕ → {α β : Type} → (α → β) → Prop
  | ident {n : ℕ} {α : Type} : ArithmeticLayer n (@id α)
  | natConst {n : ℕ} {α : Type} (a : ℕ) : ArithmeticLayer n (fun _ : α => a)
  | fst {n : ℕ} {α β : Type} : ArithmeticLayer n (@Prod.fst α β)
  | snd {n : ℕ} {α β : Type} : ArithmeticLayer n (@Prod.snd α β)
  | natAdd {n : ℕ} : ArithmeticLayer n (fun p : ℕ×ℕ => p.1+p.2)
  | natMul {n : ℕ} : ArithmeticLayer n (fun p : ℕ×ℕ => p.1*p.2)
  | natPow {n : ℕ} : ArithmeticLayer n (fun p : ℕ×ℕ => p.1^p.2)
  | natMax {n : ℕ} : ArithmeticLayer n (fun p : ℕ×ℕ => max p.1 p.2)
  | natPred {n : ℕ} : ArithmeticLayer n Nat.pred
  | comp {n : ℕ} {α β γ : Type} {f : β → γ} {g : α → β} :
      ArithmeticLayer n f → ArithmeticLayer n g → ArithmeticLayer n (f ∘ g)
  | pair {n : ℕ} {α β γ : Type} {f : α → β} {g : α → γ} :
      ArithmeticLayer n f → ArithmeticLayer n g → ArithmeticLayer n (fun x => (f x,g x))
  | lift {n : ℕ} {α β : Type} {f : α → β} :
      ArithmeticLayer n f → ArithmeticLayer (n+1) f
  | iterate {n : ℕ} {α : Type} {t x : α → ℕ} {f : α → ℕ → ℕ} :
      ArithmeticLayer n t → ArithmeticLayer n x → ArithmeticLayer n (fun p : α×ℕ => f p.1 p.2) →
      ArithmeticLayer (n+1) (fun a => (f a)^[t a] (x a))
  | paramRec {n : ℕ} {α : Type} {a : α → ℕ} {f : α → ℕ → ℕ → ℕ} :
      ArithmeticLayer n a →
      ArithmeticLayer n (fun p : α × ℕ × ℕ => f p.1 p.2.1 p.2.2) →
      ArithmeticLayer (n+1) (fun p : α × ℕ => Nat.rec (motive := fun _ => ℕ)
        (a p.1) (f p.1) p.2)
  | recursion {n : ℕ} (a : ℕ) {f : ℕ → ℕ → ℕ} :
      ArithmeticLayer n (fun p : ℕ×ℕ => f p.1 p.2) →
      ArithmeticLayer (n+1) (fun k : ℕ => Nat.rec (motive := fun _ => ℕ) a f k)

namespace ArithmeticLayer
variable {n : ℕ} {α : Type} {f g : α → ℕ}
theorem add (hf : ArithmeticLayer n f) (hg : ArithmeticLayer n g) :
    ArithmeticLayer n (fun x => f x+g x) := .comp .natAdd (.pair hf hg)
theorem mul (hf : ArithmeticLayer n f) (hg : ArithmeticLayer n g) :
    ArithmeticLayer n (fun x => f x*g x) := .comp .natMul (.pair hf hg)
theorem pow (hf : ArithmeticLayer n f) (hg : ArithmeticLayer n g) :
    ArithmeticLayer n (fun x => f x^g x) := .comp .natPow (.pair hf hg)
theorem max (hf : ArithmeticLayer n f) (hg : ArithmeticLayer n g) :
    ArithmeticLayer n (fun x => max (f x) (g x)) := .comp .natMax (.pair hf hg)
theorem succ (hf : ArithmeticLayer n f) : ArithmeticLayer n (fun x => f x+1) :=
  hf.add (.natConst 1)
theorem comp₂ {β γ δ : Type} {F : β → γ → δ} {f : α → β} {g : α → γ}
    (hF : ArithmeticLayer n (fun p : β×γ => F p.1 p.2))
    (hf : ArithmeticLayer n f) (hg : ArithmeticLayer n g) :
    ArithmeticLayer n (fun x => F (f x) (g x)) := .comp hF (.pair hf hg)
end ArithmeticLayer

open ArithmeticLayer

theorem layer_binaryTaggedBudget : ArithmeticLayer 1 binaryTaggedBudget := by
  unfold binaryTaggedBudget productBudget
  have hs : ArithmeticLayer 0 (fun p : ℕ×ℕ => p.1) := .fst
  have hm : ArithmeticLayer 0 (fun p : ℕ×ℕ => p.2) := .snd
  have hp := hs.pow ((natConst 3).pow hs)
  have he := (natConst 4).pow (hs.mul hm)
  exact .iterate .ident (.natConst 1) (hm.mul ((natConst 2).pow (hp.pow he).succ))

theorem layer_evaluationStep : ArithmeticLayer 1 evaluationStep := by
  have hm : ArithmeticLayer 1 (fun x : ℕ => x*x) := ident.mul ident
  exact ((ident.succ.add hm).add (ident.pow (ident.pow hm))).add layer_binaryTaggedBudget

theorem layer_rankedBudget : ArithmeticLayer 2 (fun p : ℕ×ℕ => rankedBudget p.1 p.2) := by
  exact .iterate .fst ((natConst 1).max (fst.max snd)) (layer_evaluationStep.comp .snd)

theorem layer_rankScale : ArithmeticLayer 0 rankScale := by
  have hn : ArithmeticLayer 0 (fun n : ℕ => n+2) := ident.add (.natConst 2)
  exact (((hn.pow hn).pow (.natConst 2)).add hn).add (.natConst 10)

theorem layer_rankTransfer : ArithmeticLayer 0 (fun p : ℕ×ℕ => rankTransfer p.1 p.2) := by
  have hd : ArithmeticLayer 0 (fun p : ℕ×ℕ => rankScale p.1) := layer_rankScale.comp .fst
  exact (natConst 1).add (hd.mul ((snd.add ((natConst 2).mul hd)).add (.natConst 5)))

theorem layer_rankIncrement : ArithmeticLayer 0 (fun p : ℕ×ℕ => rankIncrement p.1 p.2) := by
  have hd : ArithmeticLayer 0 (fun p : ℕ×ℕ => rankScale p.1) := layer_rankScale.comp .fst
  have ht := layer_rankTransfer.comp₂ fst layer_rankTransfer
  exact (((natConst 2).mul ht).add (hd.mul (hd.add (.natConst 8)))).add
    ((natConst 10).mul hd) |>.add (.natConst 20)

theorem layer_rankStep : ArithmeticLayer 0 (fun p : ℕ×ℕ => rankStep p.1 p.2) := by
  have hn : ArithmeticLayer 0 (fun p : ℕ×ℕ => p.1+2) := fst.add (.natConst 2)
  exact (((natConst 1).add (hn.mul layer_rankIncrement)).add layer_rankTransfer).add hn |>.add (.natConst 3)

theorem layer_rankBudget : ArithmeticLayer 1 rankBudget := by
  have h : ArithmeticLayer 1 (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 rankStep n) := .recursion 1 layer_rankStep
  have eq : (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 rankStep n) = rankBudget := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => change rankStep n _ = rankStep n _; rw [ih]
  exact eq ▸ h

theorem layer_regularRank : ArithmeticLayer 1 regularRank := layer_rankBudget.comp .natPred

/-- Two recursion layers over elementary arithmetic suffice for the actual
uniform witness bound in Theorem 1. -/
theorem layer_uniformActionBudget :
    ArithmeticLayer 2 (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => uniformActionBudget p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := ℕ × ℕ × ℕ × ℕ × ℕ
  have hr : ArithmeticLayer 2 (fun p : P => p.1) := .fst
  have ha : ArithmeticLayer 2 (fun p : P => p.2.1) := fst.comp snd
  have hQ : ArithmeticLayer 2 (fun p : P => p.2.2.1) := fst.comp (snd.comp snd)
  have hl : ArithmeticLayer 2 (fun p : P => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hk : ArithmeticLayer 2 (fun p : P => p.2.2.2.2+1) := (snd.comp (snd.comp (snd.comp snd))).succ
  let c (p : P) := regularRank p.1
  have hc : ArithmeticLayer 2 c := layer_regularRank.lift.comp hr
  let U (p : P) := rankedBudget (c p) 1
  have hU : ArithmeticLayer 2 U := layer_rankedBudget.comp₂ hc (.natConst 1)
  let j (p : P) := uniformIterations p.1 p.2.1 p.2.2.1
  have hj : ArithmeticLayer 2 j := ((hQ.mul ha).mul (ha.add hr).succ).mul hU
  let d (p : P) := c p+j p*(c p+2*p.1+2)
  have hd : ArithmeticLayer 2 d := hc.add (hj.mul ((hc.add ((natConst 2).mul hr)).add (.natConst 2)))
  let e (p : P) := 1+p.2.1*(d p+p.2.1+p.1+5)
  have he : ArithmeticLayer 2 e := (natConst 1).add (ha.mul (((hd.add ha).add hr).add (.natConst 5)))
  have hp := hU.pow (hj.succ.mul ha)
  exact (((hk.mul ha).mul (hQ.mul hp)).mul (layer_rankedBudget.comp₂ he hl)).mul hr

end Equipartitions
