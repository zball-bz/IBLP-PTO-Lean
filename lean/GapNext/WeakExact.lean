import GapNext.RichSolved

/-! Recursive-code WO equivalence for weak countable recursion, the open two-block
theory and the normalized real-gap theory. The result precedes taking ordinal suprema. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open Thin Thin.Bare Thin.Bare.Reglue
open GapStudy.Fragments

theorem from_open (Q : Declared.Order) (h : Bare.proves (loose 0) Q) : derives W Q :=
  (weak_wo Q).mpr fun _ B w => (Rich.all_placements w).back B.ar.model h

theorem exact_open (Q : Declared.Order) :
    derives W Q ↔ Bare.proves (loose 0) Q :=
  ⟨to_open Q,from_open Q⟩

theorem exact_cut (Q : Declared.Order) :
    derives W Q ↔ Bare.proves RealGap.cut Q :=
  (exact_open Q).trans (RealGap.same_wo Q).symm

theorem exact_height (Q : Declared.Order) :
    derives W Q ↔ Bare.proves RealGap.tw Q :=
  (exact_open Q).trans (GapNext.same_program Q).symm

theorem primitive_height (Q : Arithmetic.Primitive.Presented) :
    proven Arithmetic.Primitive.reading W Q ↔ Bare.proves RealGap.tw Q.declared :=
  exact_height _

theorem exact_types :
    {α | ∃ Q : Declared.Order, derives W Q ∧ Q.otp = α} = Bare.types (loose 0) :=
  Set.ext fun _ => exists_congr fun Q => and_congr (exact_open Q) Iff.rfl

theorem exact_pto :
    Fragments.size Arithmetic.convention W = Bare.pto (loose 0) :=
  le_antisymm upper (Bare.pto_le fun Q p => instance_le Arithmetic.convention (from_open Q p))

theorem height_pto :
    Fragments.size Arithmetic.convention W = Bare.pto RealGap.tw :=
  exact_pto.trans GapNext.same_pto.symm

theorem cut_pto :
    Fragments.size Arithmetic.convention W = Bare.pto RealGap.cut :=
  exact_pto.trans RealGap.cut_pto.symm

#print axioms from_open
#print axioms exact_open
#print axioms exact_cut
#print axioms exact_height
#print axioms primitive_height
#print axioms exact_types
#print axioms exact_pto
#print axioms height_pto
end GapStudy.GapNext.Weak

