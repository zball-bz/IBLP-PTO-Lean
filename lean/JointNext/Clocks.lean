import Strong.Exact
import JointNext.Integer
import YNext.IntegerBands

/-! Fixed countable-ordinal recursion, compared directly with
the two-block open clock and the comprehension hierarchy. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments GapNext
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Thin
open IBLP IBLP.Shift IBLP.WF030

noncomputable abbrev fixedRank := size convention Strong.S

theorem strong_at_two : fixedRank=Shift.R IBLP.B ∧
    size Primitive.reading Strong.S=Shift.R (fromLimit 0 [2]) :=
  ⟨Strong.exact_size.trans YNext.two.symm,
    Strong.primitive_eq.trans (Strong.exact_size.trans (YNext.two.symm.trans (congrArg _ from02.symm)))⟩

theorem fixed_spectrum : RealizedAt Strong.S (fromLimit 0 [2]) := by
  rw [from02]
  exact exact_spectrum Strong.low Path.belowB strong_at_two.1

theorem scale :
    size convention (Tagged.T 0) < weakRank ∧
    weakRank < R (fromLimit 0 [2,2]) ∧
    R (fromLimit 0 [2,2]) < fixedRank ∧
    fixedRank < R (op D 1) ∧
    R (op D 1) < size convention (Tagged.T 1) ∧
    size convention (Tagged.T 1)<size convention Tagged.Z :=
  ⟨one_zero.symm.trans_lt two_clocks.1,two_clocks.2.1,
    two_clocks.2.2.1.trans_eq strong_at_two.1.symm,strong_at_two.1.trans_lt early_steps.2.1,
    between_zero_and_one.2.2,ca_below_z3 _⟩

theorem new_program {α : Ordinal.{0}} (lo : fixedRank≤α)
    (hi : α<size convention (Tagged.T 1)) :
    ∃ p : Primitive.Presented, p.otp=α ∧
      ¬proven Primitive.reading Weak.W p ∧ ¬proven Primitive.reading Strong.S p ∧
      (∀ j, proven Primitive.reading (Tagged.T j) p ↔ 0<j) ∧ proven Primitive.reading Tagged.Z p := by
  obtain ⟨p,g,e⟩ := (Primitive.full_spectrum (Tagged.mono (Nat.zero_le 1))).mpr
    (hi.trans_eq (Recode.level 1).symm)
  have no : ¬proven Primitive.reading Strong.S p :=
    fun t => ((Primitive.recursive_spectrum Strong.low).mp
      ⟨p.declared,t,p.same_type.trans e⟩).not_ge lo
  refine ⟨p,e,fun t => no (Strong.includes_weak p.declared t),no,?_,
    g.mono (Tagged.included _)⟩
  intro j
  cases j with
  | zero => exact ⟨fun t => (no (t.mono Strong.low)).elim,fun h => (Nat.lt_irrefl 0 h).elim⟩
  | succ j => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => g.mono (Tagged.mono (by omega))⟩

theorem first_missing : ∃ p : Primitive.Presented, p.otp=R IBLP.B ∧
    ¬proven Primitive.reading Weak.W p ∧ ¬proven Primitive.reading Strong.S p ∧
    (∀ j, proven Primitive.reading (Tagged.T j) p ↔ 0<j) ∧ proven Primitive.reading Tagged.Z p :=
  new_program strong_at_two.1.le (early_steps.2.1.trans between_zero_and_one.2.2)

theorem strong_y :
    fixedRank=Ordinal.type OneY.Numeric.GeneratedLt ∧ fixedRank=OmegaY.PTO.b 2 ∧
    fixedRank<Original.G 1 (by decide) ∧ Original.G 1 (by decide)<OmegaY.PTO.omegaType := by
  obtain ⟨b,_,_,h,u⟩ := YNext.Calibration.weak_omega
  exact ⟨Strong.exact_size,strong_at_two.1.trans b,strong_at_two.1.trans_lt h,u⟩

#print axioms strong_at_two
#print axioms fixed_spectrum
#print axioms scale
#print axioms first_missing
#print axioms strong_y
end GapStudy.Joint

