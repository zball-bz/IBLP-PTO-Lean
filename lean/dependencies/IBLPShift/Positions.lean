import IBLPShift.Peak
import GapBridge.Limit

/-!
# Arithmetic theories above the base seed

The rank calculation on either side is absolute. The hypothesis
calibrates only the base, not its epsilon extension or their limit.
-/
namespace IBLP.Shift
open Ordinal WF030 OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap
open OmegaY.PTO.Gap.Original

theorem finite_positions (d n : ℕ) (cal : R (F d) = b (d+1)) :
    R (climb (F d) (n+1)) = woPTO aca₀ {Scale.ax d n} ∧
    R (climb (F d) (n+1)) = woPTO strongBase {Scale.ax d n} := by
  rw [climb_type (peak_path d) (List.length_pos_iff.mpr (F_ne _)),cal]
  exact ⟨(Scale.finite_exact d n).1.symm,(Scale.finite_exact d n).2.symm⟩

theorem limit_position (d : ℕ) (cal : R (F d) = b (d+1)) :
    R (peak (F d)) = woPTO aca₀ (Scale.scheme d) ∧
    R (peak (F d)) = woPTO strongBase (Scale.scheme d) := by
  rw [peak_seed,cal]
  exact ⟨(Scale.exact_limit d).1.symm,(Scale.exact_limit d).2.symm⟩

theorem three_cuts :
    R (ones 12)=epsilonAbove (R IBLP.B) ∧ R code02=nextLimit (R IBLP.B) ∧
    woPTO aca₀ {Dynamic.allBands 1} < woPTO aca₀ (Scale.scheme 1) ∧
    woPTO aca₀ (Scale.scheme 1) ≤ G 1 (by decide) := by
  rw [(Dynamic.full_exact _).1,(Scale.exact_limit _).1]
  have a := epsilon_interval 1 (by decide)
  exact ⟨at02_rank,peak_02,a.1,a.2.1⟩

theorem conditional_positions (cal : R IBLP.B = type OneY.Numeric.GeneratedLt) :
    R (ones 12) = woPTO aca₀ {Dynamic.allBands 1} ∧
    R code02 = woPTO aca₀ (Scale.scheme 1) ∧
    R (ones 12) < R code02 ∧ R code02 ≤ G 1 (by decide) ∧
    G 1 (by decide) ≤ mu 2 7 ∧ mu 2 7 < b 3 := by
  have p := peak_02_if cal
  exact ⟨gap_relation.mpr cal,by rw [code02_eq];exact (limit_position 1
    (cal.trans rank_calibration.2.symm)).1,p.1,p.2,(one_tower).2⟩

#check three_cuts
#check conditional_positions
#print axioms three_cuts
#print axioms conditional_positions
#print axioms finite_positions
end IBLP.Shift
