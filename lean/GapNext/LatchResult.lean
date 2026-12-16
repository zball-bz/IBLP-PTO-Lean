import GapNext.LatchEntries

/-! A direct strict bound up to ten letters, without assuming a value for either of the two longer prefixes. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Latch

namespace Ten
open OneY OneY.Numeric Native
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem sole (e : Hazard 10 board z x p) : z=5 ∧ x=6 ∧ p=3 := by
  have a := second_col e.second
  have b := e.lt
  have c := e.last
  have r := e.left
  obtain rfl : z=5 := by omega
  have v := e.live
  have h : x<7 := by by_contra! l;exact v.ne' (tail l c)
  obtain rfl : x=6 := by omega
  have w := e.wide
  rw [low_read (by omega) c,low] at w
  exact ⟨rfl,rfl,by split_ifs at w <;> omega⟩

theorem chart : Chart 10 board := by
  refine ⟨main,?_⟩
  intro z x p e
  obtain ⟨rfl,rfl,rfl⟩ := sole e
  refine ⟨rfl,rfl,low_read (by decide) (by decide),?_,?_,?_,?_⟩
  · intro y a b
    rw [low_read a (by omega)]
    rfl
  · intro y a b
    rw [high_read (by omega) b,high,if_neg (by omega)]
  · intro i y l m v q
    rw [low_read (m.trans v.le) q]
    rcases (show i=4 ∨ i=5 ∨ i=6 by omega) with rfl|rfl|rfl
    all_goals
      change (if y=_ then 3 else if y≤6 then 1 else 0)=0
      split_ifs <;> omega
  intro _ w e f _ y v q
  have := second_col e
  obtain rfl : w=5 := by omega
  exact tail v q

theorem ten_bound : rho ten < depth second :=
  chart_bound (t:=ten) (D:=board) shallow (fun _ _ _ => rfl) chart

theorem ten_strict : rho OneY.Star.b < rho ten ∧ rho ten < SpineOrder.rank 8 :=
  ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=expr.values) (n:=7) (by decide)),ten_bound.trans strict⟩

theorem weak : rho ten < Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  ten_strict.2.trans (Spines.strict 8)

open OmegaY.PTO.Gap
theorem bare : rho ten < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  weak.trans_eq Weak.exact_pto

#print axioms ten_strict
#print axioms weak
#print axioms bare
end Ten
end Latch
end Twin
end GapStudy.GapNext.Leaf
