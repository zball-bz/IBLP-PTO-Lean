import IBLPShift.Next
import GapBridge.Full

/-!
# Two independent epsilon steps and the exact remaining premise

No comparison between iBLP and a Y order is declared as an axiom.
The first three theorems have no mathematical hypotheses. The two
conditional theorems visibly take rank calibrations as arguments.
-/
namespace IBLP.Shift
open Ordinal WF030 OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap

theorem two_steps :
    R (ones 12) = epsilonAbove (R IBLP.B) ∧
    woPTO aca₀ {Dynamic.allBands 1} = epsilonAbove (type OneY.Numeric.GeneratedLt) ∧
    woPTO aca₀ {Dynamic.allBands 1} ≤ Original.G 1 (by decide) :=
  ⟨at02_rank,(Dynamic.full_exact 1).1.trans (congrArg _ rank_calibration.2),
    (Dynamic.full_exact 1).1.trans_le (Original.strengthened 1 (by decide)).2.1⟩

theorem external_sum :
    (⨆ n, woPTO aca₀ {OmegaY.PTO.Sentence.scheme 1 n}) = type OneY.Numeric.GeneratedLt :=
  (Single.fixed 0).ciSup_eq.trans rank_calibration.2

theorem uniform_jump :
    woPTO aca₀ {Dynamic.allBands 1} =
      epsilonAbove (⨆ n, woPTO aca₀ {OmegaY.PTO.Sentence.scheme 1 n}) := by
  rw [external_sum,two_steps.2.1]

theorem if_B (calibration : R IBLP.B=type OneY.Numeric.GeneratedLt) :
    R (ones 12) = woPTO aca₀ {Dynamic.allBands 1} ∧
    R (ones 12) ≤ Original.G 1 (by decide) := by
  have h := two_steps
  rw [h.1,calibration,h.2.1]
  exact ⟨rfl,Original.one_gap.1⟩

theorem if_F (d : ℕ) (pos : 0<d) (at_d : R (F d)=b (d+1))
    (at_next : R (F (d+1))=b (d+2)) :
    R (F d) < R (after (F d)) ∧ R (after (F d)) = woPTO aca₀ {Dynamic.allBands d} ∧
    R (after (F d)) ≤ Original.G d pos ∧ Original.G d pos < R (F (d+1)) := by
  have a := Original.strengthened d pos
  rw [after_eq (F_ne d) (next_path_F d),at_d,at_next,(Dynamic.full_exact d).1]
  exact ⟨a.1,rfl,a.2.1,a.2.2.1.trans_lt a.2.2.2⟩

theorem if_all (h : ∀ n, R (F (n+2))=b (n+3)) :
    R J=omegaType ∧
      R J=(⨆ d : {k : ℕ // 0 < k}, Original.G d.val d.property) := by
  have a : R J=omegaType := by
    rw [J_sup,← (seeds_cofinal 3).ciSup_eq]
    exact iSup_congr h
  exact ⟨a,a.trans Original.positive_sup.symm⟩

#check IBLP.Shift.two_steps
#check IBLP.Shift.if_B
#print axioms two_steps
#print axioms external_sum
#print axioms if_B
#print axioms if_F
#print axioms if_all
end IBLP.Shift
