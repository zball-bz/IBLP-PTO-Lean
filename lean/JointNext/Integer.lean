import Strong.Window
import YNext.BandsExact
import GapNext.IterateWindow
import JointNext.Strict
import ZThree.AllLevels
import ZThree.DoubleEquality
import ZThree.DoubleFormulation

/-! The endpoint conventions determine the shifts. The diagrams
in the second and third assertions use the literal op parameter.
The full one-dimensional language is reached only at 02. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments GapNext
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Thin Bare Bare.Reglue
open IBLP IBLP.Shift IBLP.WF030

def positive : ℕ → Diagram
  | 0 => fromLimit 0 [1]
  | d+1 => fromLimit 0 [2,d+2]

theorem value (d : ℕ) : R (positive d)=seedRank (d+2) := by
  cases d with
  | zero => exact YNext.address.1
  | succ d => exact (YNext.address_integer d).1

theorem at_integer (n : ℕ) (k : 2≤n) :
    R (op IBLP.B n)=rho (seedWord (n+1)) ∧ (seedWord (n+1)).val.values=[1,n+2] ∧
    R (op IBLP.B n)=pto (minus n) ∧ R (op IBLP.B n)=pto (plus n) := by
  have e : R (op IBLP.B n)=seedRank (n+1) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le k
    rw [Nat.add_comm 2,YNext.Tower.numbered (d:=d+1) (Nat.succ_pos _)]
    exact YNext.band_exact _
  obtain ⟨a,b⟩ := integer_points (show 0<n by omega)
  exact ⟨e,rfl,e.trans a.symm,e.trans b.symm⟩

theorem interleave (d : ℕ) :
    R (positive d) < pto (loose d) ∧ pto (loose d)<R (positive (d+1)) ∧
    R (positive (d+1)) = pto (oneMore d) ∧
    R (positive (d+1)) < R IBLP.B := by
  have t := Iterate.window d
  exact ⟨(value _).trans_lt t.1,t.2.trans_eq (value _).symm,
    (value _).trans (collect_seed _).2.symm,((value _).trans_lt (rho_lt_alpha _)).trans_eq YNext.two.symm⟩

theorem two_clocks :
    R (fromLimit 0 [1])<weakRank ∧
    weakRank<R (fromLimit 0 [2,2]) ∧ R (fromLimit 0 [2,2])<R IBLP.B ∧
    R IBLP.B ≤ size convention Strong.S := by
  have p := interleave 0
  exact ⟨p.1.trans_eq Weak.exact_pto.symm,Weak.exact_pto.trans_lt p.2.1,
    p.2.2.2,by rw [←from02];exact Strong.lower02⟩

theorem no_missing_cuts (α : Ordinal.{0}) (l : α<R IBLP.B) :
    ∃ p : Primitive.Presented, proven Primitive.reading Strong.S p ∧ p.otp=α :=
  (Primitive.full_spectrum Strong.low).mpr (l.trans_le
    (two_clocks.2.2.2.trans_eq Strong.primitive_eq.symm))

#print axioms at_integer
#print axioms interleave
#print axioms two_clocks
#print axioms no_missing_cuts
end GapStudy.Joint

