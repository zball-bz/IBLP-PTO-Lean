import YNext.GameRead

/-! Unconditional equality of the strict 02 rank and the order type
of the standard generated 1-Y language. The upper comparison uses
the bare cutoffs. The opposite inequality uses the explicit
column map in OneYLower. -/
namespace YNext
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO
open OmegaY.PTO (b root rank_calibration)

theorem band_upper (d : ℕ) : Shift.R (Bands.X d)<seedRank (2*d+9) := by
  refine Inside.upper (n:=2*d+8) (sound030.ofPath (Bands.std d)) (by omega) ?_
  exact fun _ T => Inside.Language.read_band T d (by omega)

theorem band_range (d : ℕ) :
    seedRank (d+2)≤Shift.R (Bands.X d) ∧ Shift.R (Bands.X d)<seedRank (2*d+9) :=
  ⟨Tower.levels d,band_upper d⟩

theorem alphabet_upper : Shift.R IBLP.B≤OneY.PairPTO.alpha := by
  apply le_of_forall_lt
  intro α p
  obtain ⟨_,d,h⟩ := YCompare.cover_step (sound030.ofPath Path.belowB) p
  rw [fs,if_neg (by decide : (active IBLP.B).pivot≠0)] at h
  exact h.trans_lt ((band_upper d).trans (rho_lt_alpha _))

theorem two : Shift.R IBLP.B=Ordinal.type OneY.Numeric.GeneratedLt :=
  le_antisymm alphabet_upper Tower.alphabet

theorem two_weak : Shift.R (fromLimit 0 [2])=b 2 ∧ (root 2).val.val=[1,4] := by
  rw [from02]
  exact ⟨two.trans rank_calibration.2.symm,rfl⟩

theorem small_seeds : Shift.R (F 0)=b 1 ∧ Shift.R (F 1)=b 2 :=
  ⟨first_three.1,two.trans rank_calibration.2.symm⟩

#print axioms band_upper
#print axioms alphabet_upper
#print axioms two
#print axioms two_weak
#print axioms small_seeds
end YNext
