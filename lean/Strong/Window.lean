import Strong.Lower
import GapNext.IterateResult
import YNext.OneYPrograms
import ZThree.CutSpectrum

namespace GapStudy.GapNext.Strong
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open Weak (Before)
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}


/-! The strict gap between the two clocks, without any assumed
upper bound for the simultaneous one. -/
open OneY.PairPTO
open Reduct Thin Bare Bare.Reglue
open Fragments
open IBLP IBLP.Shift IBLP.WF030

theorem includes_weak (Q : Declared.Order) (d : derives Weak.W Q) : derives S Q :=
  from_finite (r:=1) (Ceiling.includes Q d).2.1

theorem lower02 : Shift.R (fromLimit 0 [2]) ≤ size convention S := by
  rw [from02,YNext.two]
  exact lower

theorem weak_lt : size convention Weak.W < size convention S :=
  Ceiling.weak_strict.trans ((rho_lt_alpha _).trans_le lower)

theorem primitive_eq : size Primitive.reading S = size convention S :=
  Recode.equivalent low

theorem strict_witness :
    ∃ p : Primitive.Presented,
      p.otp=size convention Weak.W ∧ proven Primitive.reading S p ∧
      ¬proven Primitive.reading Weak.W p := by
  obtain ⟨p,h,w⟩ := (Primitive.full_spectrum low).mpr (weak_lt.trans_eq primitive_eq.symm)
  refine ⟨p,w,h,?_⟩
  intro u
  have l := (Primitive.full_spectrum (Γ:=Weak.W) Set.subset_union_left).mp ⟨_,u,w⟩
  exact l.ne (Recode.equivalent Set.subset_union_left).symm

theorem scattered (n : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ derives S (Declared.ofFull P) ∧
      ¬Bare.proves (loose n) (Declared.ofFull P) ∧
      Bare.pto (loose n)<(Declared.ofFull P).otp ∧
      (Declared.ofFull P).otp<seedRank (n+3) := by
  obtain ⟨P,h,_,u,_,d,_,l,t⟩ := Iterate.strict_program n
  exact ⟨_,h,from_finite (r:=n+1) u,d,l,t⟩

theorem cofinal (α : Ordinal.{0}) (h : α<Shift.R IBLP.B) :
    ∃ P : Presentation, NoSearch P.index ∧ derives S (Declared.ofFull P) ∧
      α<P.otp ∧ P.otp<Shift.R IBLP.B := by
  obtain ⟨P,k,e,u⟩ := (YNext.Calibration.covered α).mp h
  obtain ⟨d,p⟩ := YNext.Calibration.strict_bare (Q:=Declared.ofFull P) (.inl e)
  exact ⟨P,k,from_union e,u,(Declared.full_le P).trans_lt (p.trans (YNext.Tower.strict_block d))⟩

#print axioms includes_weak
#print axioms lower02
#print axioms strict_witness
#print axioms scattered
#print axioms cofinal

end GapStudy.GapNext.Strong
