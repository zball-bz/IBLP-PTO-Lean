import YNext.OneYPrograms
import IBLPShift.Positions

/-! The calibration premise in the old 02/Positions calculation
is now discharged. The ordinal operations, physical addresses,
and the WO schemes on the other side are unchanged. -/
namespace YNext.Calibration
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO OmegaY.PTO.Gap Thin Bare Bare.Reglue
open GapStudy GapStudy.History


theorem adjacent (d : ℕ) (h : d≤1) : Shift.R (F d)=b (d+1) := by
  rcases Nat.eq_zero_or_pos d with rfl|p
  · exact small_seeds.1
  rw [show d=1 by omega];exact small_seeds.2

theorem finite_at (d : ℕ) (h : d≤1) (n : ℕ) :
    Shift.R (climb (F d) (n+1))=woPTO aca₀ {Scale.ax d n} ∧
    Shift.R (climb (F d) (n+1))=woPTO strongBase {Scale.ax d n} :=
  finite_positions d n (adjacent d h)

theorem limit_at (d : ℕ) (h : d≤1) :
    Shift.R (peak (F d))=woPTO aca₀ (Scale.scheme d) ∧
    Shift.R (peak (F d))=woPTO strongBase (Scale.scheme d) :=
  limit_position d (adjacent d h)

theorem gap_positions :
    Shift.R IBLP.B<Shift.R (ones 12) ∧
    Shift.R (ones 12)=woPTO aca₀ {Dynamic.allBands 1} ∧
    Shift.R (ones 12)=woPTO strongBase {Dynamic.allBands 1} ∧
    Shift.R (ones 12)<Shift.R code02 ∧
    Shift.R code02=woPTO aca₀ (Scale.scheme 1) ∧
    Shift.R code02=woPTO strongBase (Scale.scheme 1) ∧
    Shift.R code02≤Original.G 1 (by decide) ∧
    Original.G 1 (by decide)≤mu 2 7 ∧ mu 2 7<b 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := conditional_positions two
  obtain ⟨v,w⟩ := Dynamic.full_exact 1
  exact ⟨by rw [at02_rank];exact epsilonAbove_lt _,a,(a.trans v).trans w.symm,c,b,
    code02_eq ▸ (limit_at 1 (by decide)).2,d,e,f⟩

theorem three_sums :
    Shift.R IBLP.B=(⨆ n, woPTO aca₀ {uniformF n}) ∧
    Shift.R IBLP.B=(⨆ n, woPTO aca₀ {uniformG n}) ∧
    Shift.R IBLP.B=(⨆ n, woPTO aca₀ {Sentence.scheme 1 n}) := by
  obtain ⟨a,b,c⟩ := SingleLayer.three_suprema
  exact ⟨two.trans a.symm,two.trans b.symm,two.trans c.symm⟩

#print axioms gap_positions
#print axioms finite_at
#print axioms limit_at
#print axioms three_sums
end YNext.Calibration
