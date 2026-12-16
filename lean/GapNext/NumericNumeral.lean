import GapNext.NumericTerms

/-! The old number sort reads each fixed natural code correctly. In particular pairing commutes with the inclusion of the standard numerals. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


noncomputable section
def num (R : Raw W) (n : ℕ) : N := Nat.rec R.zero (fun _ a => R.S a) n

theorem num_zero : num R 0=R.zero := rfl
theorem num_succ : num R (n+1)=R.S (num R n) := rfl
theorem num_std (n : ℕ) : num Raw.standardModel n=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num_succ,ih];rfl

theorem num_add (R : Raw W) (i j : ℕ) :
    (PA.numbers R).plus (num R i) (num R j) = num R (i+j) := by
  induction j with
  | zero => exact (PA.numbers R).add_zero _
  | succ j ih => rw [num_succ,PA.Arithmetic.add_step,ih];rfl

theorem num_mul (R : Raw W) (i j : ℕ) :
    (PA.numbers R).times (num R i) (num R j) = num R (i*j) := by
  induction j with
  | zero => exact (PA.numbers R).mul_zero _
  | succ j ih => rw [num_succ,PA.Arithmetic.mul_step,ih,num_add,Nat.mul_succ]

structure Genuine (R : Raw W) : Prop where
  ord : IsStrictTotalOrder N (W lessIndex)
  zero : ∀ x, ¬W lessIndex x R.zero
  succ : ∀ i j, ¬W lessIndex j (R.S i) ↔ W lessIndex i j
  pair : PA.PairLaw R (PA.numbers R)

namespace Genuine
variable (h : Genuine R)
include h

theorem order (i j : ℕ) : W lessIndex (num R i) (num R j) ↔ i<j := by
  have pos (x) : W lessIndex x (R.S x) := by
    have := (h.succ x x).not.mpr (h.ord.irrefl x)
    exact not_not.mp this
  have f {a b : ℕ} (l : a<b) : W lessIndex (num R a) (num R b) := by
    induction l with
    | refl => exact pos _
    | step _ ih => exact h.ord.trans _ _ _ ih (pos _)
  refine ⟨fun e => ?_,f⟩
  rcases lt_trichotomy i j with t|rfl|t
  · exact t
  · exact (h.ord.irrefl _ e).elim
  exact (h.ord.irrefl _ (h.ord.trans _ _ _ e (f t))).elim

theorem paired (i j : ℕ) : R.pair (num R i) (num R j)=num R (Nat.pair i j) := by
  have a := h.pair (num R i) (num R j)
  rw [h.order,num_mul,num_mul,num_add,num_add,num_add] at a
  unfold Nat.pair
  split
  · exact (a.1 (by assumption)).symm
  exact (a.2 (by assumption)).symm

end Genuine

namespace Term
variable {f g : Value}
theorem number (n : ℕ) : Term (fun R _ => num R n) := by
  induction n with
  | zero => exact zero
  | succ n ih => exact ih.succ

theorem operation (a : Term f) (b : Term g) (p : Code)
    {T : ∀ {N : Type} {W : ℕ → N → N → Prop}, Raw W → N → N → N}
    (e : ∀ {N : Type} {W : ℕ → N → N → Prop} (R : Raw W) x y, R.run p (R.pair x y) (T R x y)) :
    Term (fun R σ => T R (f R σ) (g R σ)) := by
  obtain ⟨k,h⟩ := a.support
  obtain ⟨l,v⟩ := b.support
  refine ⟨⟨k+l,?_⟩,?_⟩
  · intro N W R σ τ q
    rw [h R σ τ (fun i m => q i (by omega)),v R σ τ (fun i m => q i (by omega))]
  intro i
  apply ((a.pair b).rel (var i) (Raw.runIndex p)).iff
  intro N W R σ
  rw [R.graph]
  exact ⟨R.functional _ _ _ _ (e R _ _),fun q => q ▸ e R _ _⟩

theorem plus (a : Term f) (b : Term g) :
    Term (fun R σ => (PA.numbers R).plus (f R σ) (g R σ)) :=
  operation a b PA.add (T:=fun R => (PA.numbers R).plus) (fun R => (PA.numbers R).add_eval)

theorem times (a : Term f) (b : Term g) :
    Term (fun R σ => (PA.numbers R).times (f R σ) (g R σ)) :=
  operation a b PA.mul (T:=fun R => (PA.numbers R).times) (fun R => (PA.numbers R).mul_eval)

#print axioms Genuine.paired
end Term
end
end GapStudy.GapNext.Ceiling.Numeric
