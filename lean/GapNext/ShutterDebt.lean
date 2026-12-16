import GapNext.ShutterLadder

/-! Determine the genuine payer of the low-height endpoint by its two diagonals and its nearest ancestor at row two. -/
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

namespace Shutter
open Latch
namespace Twelve
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem low_payer {a : RootedRow} (h : scores a 0 x x=3) (t : scores a 1 x x=1)
    (l : p<x) (g : 1<scores a 0 p x)
    (single : ∀ y, p<y → y<x → scores a 0 y x≤1) : BadAt a 0 1 x p := by
  rw [scores,score_diag] at h t
  have hh : height a.row x=2 := Nat.succ.inj h
  have tt : height (layers a 1).row x=0 := Nat.succ.inj t
  have top : topValue a.row x=1 :=
    (layers a 1).rootsOne x (by change (rows (layers a 1).row 0).forest.parent x=none; simpa only [tt] using
      (top_parent_none (layers a 1).row ((layers a 1).positive x)))
  obtain ⟨y,e⟩ := (parent_exists_iff_lt_height a.row (a.positive x) 1).mpr (by omega)
  have u : ∃ b, BadAt a 0 1 x b := by
    obtain ⟨q,f⟩ := (parent_exists_iff_lt_height a.row (a.positive x) 0).mpr (by omega)
    obtain ⟨r,b,hb⟩ := badAt_of_top_one a (by
      have := (rows a.row 0).parent_values f
      change 0<a.row.value q ∧ a.row.value q<a.row.value x at this
      omega) top
    have v : height a.row x=r+1 := (badAt_height_and_top hb).1
    obtain rfl : r=1 := by omega
    exact ⟨b,hb⟩
  obtain ⟨b,w⟩ := u
  have eq : b=y := Option.some.inj (w.1.symm.trans e)
  subst b
  have an : (rows a.row 1).forest.Ancestor p x :=
    (score_iff (Native.level a 0) l.ne).mp g
  cases an with
  | direct h => exact (Option.some.inj (e.symm.trans h)) ▸ w
  | step q r =>
    have yl : y<x := ParentForest.Ancestor.lt (.direct e)
    have pl := q.lt
    rw [← Option.some.inj (e.symm.trans r)] at pl
    exact False.elim ((single y pl yl).not_gt
      ((score_iff (Native.level a 0) yl.ne).mpr (.direct e)))

theorem charge (n : ℕ) : BadAt (word (top n)) 0 1 (endAt n) (hub n) := by
  apply low_payer
  · exact (aligned le_rfl 0 _).trans (endpoint le_rfl)
  · exact (aligned le_rfl 1 _).trans
      (high (x:=10) (y:=10) le_rfl (by decide) le_rfl (by decide))
  · unfold hub endAt;omega
  · rw [← show flat n 0 (hub n) (endAt n) = scores (word (top n)) 0 (hub n) (endAt n) from rfl,
      aligned le_rfl,own le_rfl]
    decide
  intro y l r
  exact ((aligned (n:=n) (y:=endAt n) le_rfl 0 y).trans (lone le_rfl l r)).le

#print axioms charge
end Twelve
end Shutter
end Twin
end GapStudy.GapNext.Leaf
