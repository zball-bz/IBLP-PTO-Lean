import YNext.LimitedStart
import YNext.OneYExact

/-! A direct one-seed upper estimate for all 02 bands. The
highest band of the diagram itself uses only digit zero. -/
namespace YNext
open IBLP IBLP.WF030 IBLP.Shift OneY.PairPTO
open OmegaY.PTO.Gap.Thin

theorem next_seed (d : ℕ) : Shift.R (Bands.X d)<seedRank (d+3) := by
  refine Inside.upper (n:=d+2) (sound030.ofPath (Bands.std d)) (by omega) ?_
  exact fun _ T => Inside.Language.fixed_level T (d+1) (by omega)

theorem next_window (d : ℕ) :
    seedRank (d+2)≤Shift.R (Bands.X d) ∧ Shift.R (Bands.X d)<seedRank (d+3) :=
  ⟨Tower.levels d,next_seed d⟩

theorem next_gap (d : ℕ) : Bare.pto (Bare.plus (d+1))≤Shift.R (Bands.X d) ∧
    Shift.R (Bands.X d)<Bare.pto (Bare.minus (d+2)) := by
  rw [(Bare.integer_points (by omega : 0<d+1)).2,(Bare.integer_points (by omega : 0<d+2)).1]
  exact next_window d

theorem bound_022 :
    rho (seedWord 3)≤Shift.R (fromLimit 0 [2,2]) ∧
    Shift.R (fromLimit 0 [2,2])<rho (seedWord 4) := by
  rw [Weak.Window.concrete.1]
  exact next_window 1

#print axioms next_seed
#print axioms next_gap
#print axioms bound_022
end YNext
