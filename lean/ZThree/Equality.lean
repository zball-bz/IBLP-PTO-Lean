import ZThree.Steps
import PanelRoot.Family

/-! Positive comprehension and full third-order arithmetic, in the
same proof system and with the actual unshifted iBLP operation.
The only index j in this file is an external natural number.
The order types use the strict standard cuts. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments History
open ThreeSort.Local.Arith.Moves
open IBLP IBLP.Shift IBLP.WF030

theorem all_rows : rowFamily := ThreeSort.Local.Arith.Moves.family

theorem child_termination (j : ℕ) : Reads (j+1) (point j) := all_rows.read j

theorem child_witness (j u : ℕ) :
    ∃ q : Primitive.Presented, proven Primitive.reading (Tagged.T (j+1)) q ∧
      R (op (op D (j+2)) u) < q.otp ∧ q.otp < R (op D (j+2)) := by
  obtain ⟨q,h,l⟩ := per_child (sound030.next _) (child_termination j) u
  exact ⟨q,h,l,finite_bound j _ h⟩

theorem pi2_ca (j : ℕ) :
    size Primitive.reading (Tagged.T (j+1)) = R (op D (j+2)) ∧
    size convention (Tagged.T (j+1)) = R (op D (j+2)) :=
  all_rows.level j

theorem z3 :
    size Primitive.reading Tagged.Z = R D ∧ size convention Tagged.Z = R D :=
  all_rows.total

theorem pi2_ca_order (j : ℕ) :
    size convention (Tagged.T (j+1)) =
      @Ordinal.type _ (priorTo (op D (j+2))) (order_below (IBLP.Shift.TR.seed_path j)) :=
  (pi2_ca j).2.trans (strict_rank (IBLP.Shift.TR.seed_path j)).symm

theorem z3_order :
    size convention Tagged.Z = @Ordinal.type _ (priorTo D) (order_below (.here _)) :=
  z3.2.trans (strict_rank (.here _)).symm

theorem pi2_ca_spectrum (j : ℕ) : RealizedAt (Tagged.T (j+1)) (op D (j+2)) :=
  all_rows.fragment_spectrum j

theorem z3_spectrum : RealizedAt Tagged.Z D := all_rows.whole_spectrum

#print axioms all_rows
#print axioms child_termination
#print axioms child_witness
#print axioms pi2_ca
#print axioms z3
#print axioms pi2_ca_order
#print axioms z3_order
#print axioms pi2_ca_spectrum
#print axioms z3_spectrum
end GapStudy.Joint
