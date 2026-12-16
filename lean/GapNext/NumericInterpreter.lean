import GapNext.NumericNumeral

/-! One fixed arithmetic test represents all program graphs, including unbounded search. The constructor equations use the pinned Nat.Partrec.Code coding. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


open Denumerable
noncomputable section

def check (p y : ℕ) := y ∈ (ofNat Code p.unpair.1).eval p.unpair.2

theorem universal : ∃ i, standard i=check := by
  apply standard_names
  let T := fun z : ℕ × ℕ => fun k : ℕ =>
    Code.evaln k (ofNat Code z.1.unpair.1) z.1.unpair.2=some z.2
  have p : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => T z.1 z.2) := by
    have a : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1.unpair) :=
      Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)
    have b := (Primrec.ofNat Code).comp (Primrec.fst.comp a)
    exact Primrec.eq.comp (Code.primrec_evaln.comp ((Primrec.snd.pair b).pair (Primrec.snd.comp a)))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
  have f : Partrec (fun z => Nat.rfind fun k => Part.some (decide (T z k))) :=
    Partrec.rfind p.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  rw [check,Code.evaln_complete]
  constructor
  · intro h
    obtain ⟨k,t,_⟩ := Nat.rfind_dom.mp h
    exact ⟨k,of_decide_eq_true (Part.mem_some_iff.mp t).symm⟩
  rintro ⟨k,h⟩
  exact Nat.rfind_dom.mpr ⟨k,Part.mem_some_iff.mpr (decide_eq_true h).symm,fun _ => trivial⟩

def runId : ℕ := universal.choose

def Run (R : Raw W) (i x y : N) := W runId (R.pair i x) y

theorem reference (i x y : ℕ) : Run Raw.standardModel i x y ↔ y ∈ (ofNat Code i).eval x := by
  rw [Run,runId,universal.choose_spec,check]
  change y ∈ (ofNat Code (Nat.pair i x).unpair.1).eval (Nat.pair i x).unpair.2 ↔ _
  rw [Nat.unpair_pair]

theorem fixed (c : Code) (x y : ℕ) : Run Raw.standardModel (indexOf c) x y ↔
    Raw.standardModel.run c x y := by
  rw [reference,indexOf,ofNat_encode]
  rfl

def build (R : Raw W) (n : ℕ) (x : N) :=
  let B := PA.numbers R
  B.plus (B.times (num R 4) x) (num R n)

theorem building (R : Raw W) (n i : ℕ) : build R n (num R i)=num R (4*i+n) := by
  simp only [build,num_mul,num_add]

namespace Genuine
variable (h : Genuine R)
include h

theorem pair_code (c d : Code) :
    build R 4 (R.pair (num R (indexOf c)) (num R (indexOf d)))=num R (indexOf (.pair c d)) := by
  rw [h.paired,building]
  simp only [indexOf,Code.encodeCode_eq,Code.encodeCode]
  congr 1
  omega

theorem comp_code (c d : Code) :
    build R 6 (R.pair (num R (indexOf c)) (num R (indexOf d)))=num R (indexOf (.comp c d)) := by
  rw [h.paired,building]
  simp only [indexOf,Code.encodeCode_eq,Code.encodeCode]
  congr 1
  omega

theorem prec_code (c d : Code) :
    build R 5 (R.pair (num R (indexOf c)) (num R (indexOf d)))=num R (indexOf (.prec c d)) := by
  rw [h.paired,building]
  simp only [indexOf,Code.encodeCode_eq,Code.encodeCode]
  congr 1
  omega
end Genuine

theorem seek_code (R : Raw W) (c : Code) :
    build R 7 (num R (indexOf c))=num R (indexOf (.rfind' c)) := by
  rw [building]
  simp only [indexOf,Code.encodeCode_eq,Code.encodeCode]
  congr 1
  omega

namespace Term
variable {f g l : Value}
theorem run (h : Term f) (u : Term g) (v : Term l) :
    Expressed (fun R σ => Run R (f R σ) (g R σ) (l R σ)) :=
  (h.pair u).rel v runId
theorem build (h : Term f) (n : ℕ) : Term (fun R σ => Numeric.build R n (f R σ)) :=
  ((number 4).times h).plus (number n)
end Term
#print axioms universal
end
end GapStudy.GapNext.Ceiling.Numeric
