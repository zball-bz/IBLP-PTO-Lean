import KPLevels.OmegaK
import YNext.OneYPrograms
import YNext.WeakBounds
import ZThree.AllLevels

/-! Location in the unshifted iBLP ranks, and a single primitive
comparison program separating both stronger systems from the
fixed countable-ordinal clock. The order K versus the arbitrary
real-domain recursion is not decided by these bounds. -/
namespace GapStudy.Separation.Schema
open IBLP IBLP.Shift IBLP.WF030
open OmegaY.PTO OmegaY.PTO.Gap Thin
open OneY.PairPTO OneY.PairPTO.Calibration
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic Fragments

theorem clock_eq : size convention GapNext.Strong.S=Shift.R (fromLimit 0 [2]) := by
  rw [from02,GapNext.Strong.exact_size,YNext.two]
  rfl

theorem same_separator :
    ∃ P : Presentation, NoSearch P.index ∧ Shift.R (fromLimit 0 [2])<P.otp ∧
      Bare.proves KNamed (Declared.ofFull P) ∧ derives RealClock.R (Declared.ofFull P) ∧
      ¬derives GapNext.Strong.S (Declared.ofFull P) := by
  obtain ⟨P,n,q,l,t,_⟩ := YNext.Calibration.gap_witness
  rw [from02]
  exact ⟨P,n,l,dimension_to_K q,RealClock.from_dimension q,
    fun h => t ((GapNext.Strong.exact_union _).mp h)⟩

theorem K_window :
    Shift.R (fromLimit 0 [2]) < omegaType ∧
    Shift.R (fromLimit 0 [3,0,1,1,1]) ≤ omegaType ∧ omegaType ≤ Bare.pto KNamed :=
  ⟨clock_eq.symm.trans_lt (GapNext.Strong.exact_size.trans_lt Phases.one_strict),
    YNext.Omega.address_upper,omega_to_K⟩

theorem real_window :
    Shift.R (fromLimit 0 [3,0,1,1,1]) ≤ omegaType ∧
    omegaType ≤ size convention RealClock.R ∧
    size convention RealClock.R ≤ Shift.R (op D 2) ∧
    size convention RealClock.R ≤ Bare.pto DeltaK :=
  ⟨YNext.Omega.address_upper,RealClock.omega_lower,
    RealClock.bound_CA₁.trans_eq (Joint.pi2_ca 0).2,real_upper⟩

theorem real_primitive :
    size Primitive.reading RealClock.R = size convention RealClock.R :=
  Recode.equivalent RealClock.low

theorem diagram_chain :
    Shift.R (fromLimit 0 [2]) < Bare.pto KNamed ∧
    Shift.R (fromLimit 0 [2]) < size convention RealClock.R ∧
    omegaType ≤ Shift.R (op D 2) ∧ Shift.R (op D 2)<Shift.R D :=
  ⟨clock_eq.symm.trans_lt fixed_lt_K,clock_eq.symm.trans_lt fixed_lt_R,
    RealClock.omega_lower.trans real_window.2.2.1,Joint.root_step 0⟩

#print axioms same_separator
#print axioms K_window
#print axioms real_window
#print axioms diagram_chain
end GapStudy.Separation.Schema
