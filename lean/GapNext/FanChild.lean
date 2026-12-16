import GapNext.FanCross

/-! Every high child remains a bottom-row sender. At a height-one payment the entire suffix consists of children. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Charge
variable (H : Charge D u c k j)
include H

theorem old_child (e : Star D (u+1) x y) (l : y<b) (v : b<u+1) :
    Score.updated (D 0) c u k 0 y b ≤ 1 := by
  have a := H.sep.low_child e l v
  unfold Score.updated
  split
  · next p =>
    have g := H.higher p.1.1
    have z := H.sep.low.diag (H.lt.trans H.un)
    have t : D 0 c c=1 := by omega
    rcases p.1.2.1.lt_or_eq with d|rfl
    · have s := H.sep.small g t (d.trans l) (Nat.le_of_lt_succ v)
      have := H.sep.separate s d l le_rfl v
      omega
    exact False.elim (p.1.1.ne (H.child e).1.symm)
  exact a

theorem low_child (s : Star (D.copy c u k j) (u+(u-c)+1) x y)
    (l : y<b) (v : b<u+(u-c)+1) : D.copy c u k j 0 y b ≤ 1 := by
  have cu := H.lt
  have un := H.un
  unfold Scores.copy
  rcases H.high_primary s with ⟨e,p⟩|⟨x',y',rfl,rfl,p⟩
  · by_cases t : b<u
    · rw [Score.copy_internal t]
      exact H.sep.low_child p l (t.trans un)
    let w := b-(u-c)
    have a : c≤w := by unfold w;omega
    have r : b=old c u w := by rw [old_of_ge a];unfold w;omega
    rw [r]
    rcases lt_or_ge y c with q|q
    · rw [←old_of_lt (u:=u) q,Score.copy_old cu (by omega),Score.updated_frozen q]
      exact H.sep.low_child p (by omega) (by unfold w;omega)
    rw [Score.copy_cross cu q e a,Score.seam]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (H.sep.low_child p e un))
  by_cases t : b<u
  · have d : y'<c := by by_contra a;rw [old_of_ge (not_lt.mp a)] at l;omega
    rw [Score.copy_internal t,old_of_lt d]
    rw [old_of_lt d] at l
    exact H.sep.low_child p l (t.trans un)
  let w := b-(u-c)
  have a : c≤w := by unfold w;omega
  have r : b=old c u w := by rw [old_of_ge a];unfold w;omega
  have m := (monotone c u).lt_iff_lt.mp (l.trans_eq r)
  rw [r,Score.copy_old cu m.le]
  exact H.old_child p m (by unfold w;omega)

#print axioms low_child
end Charge
end Fan
end GapStudy.GapNext.Leaf

