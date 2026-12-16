import JointNext.First
import Carry.OpenStrict
import YNext.TwoAnchors

/-! Combine three independent calculations at the first two integer
marks. The middle strict lower bound does not require a guess for any
intermediate Y word. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic ThreeSort.Inner Fragments
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Thin Bare Bare.Reglue
open GapNext.Weak IBLP IBLP.Shift IBLP.WF030

theorem first_weak_program (q : Declared.Order) (p : proven rec₂ Z2 q) : derives W q :=
  (exact_height q).mpr (low_to_tw _ ((rec_program q).mpr p))

theorem first_weak (q : Declared.Order) :
    (proven rec₂ Z2 q ↔ Bare.proves (minus 1) q) ∧
    (derives W q ↔ Bare.proves (loose 0) q) ∧
    (derives W q ↔ Bare.proves RealGap.tw q) ∧
    (proven rec₂ Z2 q → derives W q) ∧
    (derives W q → Bare.proves (minus 2) q) :=
  ⟨first_program q,exact_open q,exact_height q,first_weak_program q,
    fun e => (between 0 _).2 ((exact_open q).mp e)⟩

theorem weak_ordinals :
    size rec₂ Z2 < size convention W ∧
    size convention W = pto RealGap.tw ∧
    size convention W ≤ rho (seedWord 3) := by
  have d := strict_open 0
  exact ⟨(first_pto.trans (Bare.integer_points (by decide : 0<1)).1).trans_lt
    (d.1.trans_eq exact_pto.symm),height_pto,exact_pto.trans_le d.2⟩

theorem omitted : ∃ q : Declared.Order, derives W q ∧ ¬proven rec₂ Z2 q ∧
    R (fromLimit 0 [1]) < q.otp ∧ q.otp < rho (seedWord 3) := by
  have l := one_z2.trans_lt weak_ordinals.1
  have h : ∃ q : Declared.Order, derives W q ∧ R (fromLimit 0 [1]) < q.otp := by
    by_contra e
    exact l.not_ge (Fragments.upper _ fun q t => le_of_not_gt fun d => e ⟨q,t,d⟩)
  obtain ⟨q,d,e⟩ := h
  exact ⟨q,d,fun p => e.not_ge ((instance_le _ p).trans_eq one_z2.symm),e,
    strict_instance ((exact_open q).mp d)⟩

theorem window :
    R (fromLimit 0 [1]) = size rec₂ Z2 ∧
    size rec₂ Z2 < size convention W ∧
    size convention W ≤ rho (seedWord 3) ∧
    rho (seedWord 3) ≤ R (fromLimit 0 [2,2]) ∧
    R (fromLimit 0 [2,2]) < R IBLP.B ∧
    (seedWord 2).val.values=[1,3] ∧ (seedWord 3).val.values=[1,4] :=
  ⟨one_z2,weak_ordinals.1,weak_ordinals.2.2,YNext.two_thin.2.2.1,
    YNext.two_thin.2.2.2.2,YNext.address.2.1,rfl⟩

theorem weak_instance {q : Declared.Order} (d : derives W q) :
    q.otp < rho (seedWord 3) ∧ q.otp < R (fromLimit 0 [2,2]) := by
  have h := strict_instance ((exact_open q).mp d)
  exact ⟨h,h.trans_le YNext.two_thin.2.2.1⟩

#print axioms first_weak
#print axioms weak_ordinals
#print axioms omitted
#print axioms window
#print axioms weak_instance
end GapStudy.Joint
