import GapNext.FanSmall

/-! A bottom-row debt of a height-one hub ends at the next column, which has no outgoing edges. -/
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

theorem frozen_sink (v : b<u) (f : ∀ {z}, b<z → z<u+1 → D 0 b z=0) (m : b<z)
    (w : z<u+(u-c)+1) : D.copy c u k j 0 b z=0 := by
  have := H.lt
  rw [Scores.copy,Score.copy]
  split
  · exact f m (by omega)
  split
  · exact f (by omega) (by omega)
  rw [Score.seam,f v H.un,Nat.min_zero,Nat.zero_min]

theorem moved_sink (v : c≤b) (f : ∀ {z}, b<z → z<u+1 → D 0 b z=0) (m : old c u b<z)
    (w : z<u+(u-c)+1) : D.copy c u k j 0 (old c u b) z=0 := by
  have := H.lt
  rw [old_of_ge v] at m
  have e : z=old c u (z-(u-c)) := by rw [old_of_ge (by omega)];omega
  rw [e,Scores.copy,Score.copy_old H.lt (by omega)]
  exact Nat.eq_zero_of_not_pos fun p =>
    ((H.sep.low.updated_pos (H.lt.trans H.un)).mp p).ne' (f (by omega) (by omega))

theorem old_last (p : Star D (u+1) x y) (g : D 0 x x=1) (m : old c u y<b)
    (w : b<u+(u-c)+1) (e : 0<D.copy c u k j 0 (old c u y) b) :
    b=old c u y+1 ∧ ∀ {z}, b<z → z<u+(u-c)+1 → D.copy c u k j 0 b z=0 := by
  have cu := H.lt
  by_cases h : b<u
  · have s : y<c := by by_contra a;rw [old_of_ge (not_lt.mp a)] at m;omega
    rw [old_of_lt s] at m e ⊢
    rw [Scores.copy,Score.copy_internal h] at e
    have a := H.sep.last p g m (h.trans H.un) e
    exact ⟨a.1,H.frozen_sink h a.2⟩
  let v := b-(u-c)
  have a : c≤v := by unfold v;omega
  have q : b=old c u v := by rw [old_of_ge a];unfold v;omega
  rw [q] at m e ⊢
  have t := (monotone c u).lt_iff_lt.mp m
  rw [Scores.copy,Score.copy_old cu t.le] at e
  have m' := H.sep.last p g t (by unfold v;omega)
    ((H.sep.low.updated_pos (H.lt.trans H.un)).mp e)
  have l : c≤y := by
    by_contra w
    have r := m'.1
    have n : c=v := by omega
    exact H.live.ne' (n.symm ▸ m'.2 (n ▸ cu) H.un)
  exact ⟨by rw [old_of_ge a,old_of_ge l];have := m'.1;omega,H.moved_sink a m'.2⟩

#print axioms old_last
end Charge
end Fan
end GapStudy.GapNext.Leaf

