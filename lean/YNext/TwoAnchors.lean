import YNext.Anchors
import YNext.TwoLower

/-! Transfer the 022 lower bound to the existing finite, arithmetic,
and Thin Gap calibrations. These are unconditional ordinal estimates
on the strict initial segments. -/
namespace YNext
open IBLP IBLP.Shift IBLP.WF030
open OneY.PairPTO (rho seedWord seedRank roundRank roundRank_lt)
open OmegaY.PTO.Gap.Thin

theorem two_read : seedRank 3 ≤ R (Bands.X 1) := by
  rw [←Weak.sparse 0]
  exact Band.lower_two

theorem two_widths (m : ℕ) :
    roundRank (s:=2) (by decide) m < R (Bands.X 1) :=
  (roundRank_lt _ m).trans_le two_read

theorem two_thin :
    Bare.pto (Bare.minus 2) ≤ R (fromLimit 0 [2,2]) ∧
    Bare.pto (Bare.plus 2) ≤ R (fromLimit 0 [2,2]) ∧
    rho (seedWord 3) ≤ R (fromLimit 0 [2,2]) ∧
    (seedWord 3).val.values=[1,4] ∧
    R (fromLimit 0 [2,2]) < R IBLP.B := by
  obtain ⟨a,b⟩ := Bare.integer_points (by decide : 0<2)
  rw [Weak.Window.concrete.1]
  refine ⟨a.trans_le two_read,b.trans_le two_read,two_read,rfl,?_⟩
  rw [←Weak.sparse 0]
  exact step_lt (sound030.ofPath Path.belowB) ⟨by decide,_,rfl⟩

#print axioms two_read
#print axioms two_widths
#print axioms two_thin
end YNext
