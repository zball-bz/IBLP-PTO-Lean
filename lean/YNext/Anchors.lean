import YNext.One
import Carry.MatchRank
import YCompare.FirstBand

/-! Link the unconditional four-row result back to the existing
numerical, set-theoretic and diagram interfaces. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open IBLP.Shift.BareCuts
open OneY.PairPTO (rho seedRank seedWord roundRank)
open OmegaY.PTO.Gap.Thin

theorem zero_geometry : Geometry 0 :=
  ⟨fun m => (all_widths m).le,one.le.trans_eq (OneY.PairPTO.Window.Relax.complete 0).symm⟩

theorem one_all :
    R four = Bare.pto (Bare.minus 1) ∧
    R four = Bare.pto (Bare.plus 1) ∧
    R four = rho (seedWord 2) ∧ (seedWord 2).val.values=[1,3] :=
  zero_geometry.all

theorem first_three :
    R four = OmegaY.PTO.b 1 ∧
    (OmegaY.PTO.root 1).val.val = [1,3] ∧
    R (IBLP.WF030.fromLimit 0 [2,2]) > R four := by
  have g := Weak.rises_one 0
  exact ⟨one.trans OmegaY.PTO.rank_calibration.1.symm,rfl,
    (g.1.trans g.2).trans_eq (congrArg R Weak.Window.concrete.1.symm)⟩

theorem two_small (m : ℕ) (u : m ≤ 2) :
    roundRank (s:=2) (by decide) m < R (IBLP.WF030.fromLimit 0 [2,2]) := by
  rw [Weak.Window.concrete.1]
  exact YCompare.Meter.within_two 1 (by decide) one.ge m u

#print axioms zero_geometry
#print axioms one_all
#print axioms first_three
#print axioms two_small
end YNext
