import GapNext.FiniteExact

/-! Pure arithmetic formulas, with a single syntax valid for every interpretation of the relational program equations. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


abbrev Value := ∀ {N : Type} {W : ℕ → N → N → Prop}, Raw W → (ℕ → N) → N
abbrev Law := ∀ {N : Type} {W : ℕ → N → N → Prop}, Raw W → (ℕ → N) → Prop

def FormulaFor (P : Law) (p : Formula) :=
  p.firstOrder ∧ ∀ {N : Type} {W : ℕ → N → N → Prop} (R : Raw W)
    (D : (N → Prop) → Prop) (σ : ℕ → N) (ζ : ℕ → N → Prop), p.Real W D σ ζ ↔ P R σ

def Expressed (P : Law) := ∃ p, FormulaFor P p

structure Term (f : Value) : Prop where
  support : ∃ n, ∀ {N : Type} {W : ℕ → N → N → Prop} (R : Raw W)
    (σ τ : ℕ → N), (∀ i<n, σ i=τ i) → f R σ=f R τ
  graph : ∀ i, Expressed (fun R σ => f R σ=σ i)

variable {P Q : Law} {f g : Value}

namespace Expressed

theorem iff (p : Expressed P) (e : ∀ {N : Type} {W : ℕ → N → N → Prop}
    (R : Raw W) (σ : ℕ → N), P R σ ↔ Q R σ) : Expressed Q := by
  obtain ⟨p,h,t⟩ := p
  exact ⟨p,h,fun R _ σ _ => (t R _ _ _).trans (e R σ)⟩

theorem neg (p : Expressed P) : Expressed (fun R σ => ¬P R σ) := by
  obtain ⟨p,h,t⟩ := p
  exact ⟨.neg p,h,fun R _ _ _ => not_congr (t R _ _ _)⟩

theorem and (p : Expressed P) (q : Expressed Q) :
    Expressed (fun R σ => P R σ ∧ Q R σ) := by
  obtain ⟨p,h,t⟩ := p
  obtain ⟨q,l,e⟩ := q
  exact ⟨.and p q,⟨h,l⟩,fun R _ _ _ => and_congr (t R _ _ _) (e R _ _ _)⟩

theorem imp (p : Expressed P) (q : Expressed Q) :
    Expressed (fun R σ => P R σ → Q R σ) :=
  (p.and q.neg).neg.iff (fun _ _ => by simp)

theorem equiv (p : Expressed P) (q : Expressed Q) :
    Expressed (fun R σ => P R σ ↔ Q R σ) :=
  ((p.imp q).and (q.imp p)).iff (fun _ _ => iff_iff_implies_and_implies.symm)

theorem ex (p : Expressed P) (i : ℕ) :
    Expressed (fun R σ => ∃ x, P R (update σ i x)) := by
  obtain ⟨p,h,t⟩ := p
  exact ⟨.ex i p,h,fun R _ _ _ => exists_congr fun _ => t R _ _ _⟩

theorem all (p : Expressed P) (i : ℕ) :
    Expressed (fun R σ => ∀ x, P R (update σ i x)) := by
  obtain ⟨p,h,t⟩ := p
  exact ⟨.all i p,h,fun R _ _ _ => (real_all _ _).trans (forall_congr' fun _ => t R _ _ _)⟩

theorem used (p : Expressed P) (h : ∀ σ : ℕ → ℕ, P Raw.standardModel σ) :
    ∃ q : Formula, numberTruth q ∧ FormulaFor P q := by
  obtain ⟨q,g,t⟩ := p
  refine ⟨q,⟨g,?_⟩,g,t⟩
  intro σ
  exact (q.forget_real g standard (fun _ => True) (fun _ => False) σ (fun _ _ => False)).mp
    ((t Raw.standardModel _ _ _).mpr (h σ))

#print axioms used
end Expressed
end GapStudy.GapNext.Ceiling.Numeric
