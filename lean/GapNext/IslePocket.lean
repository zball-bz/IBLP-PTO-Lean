import GapNext.IsleView

/-! The early owner may be arbitrarily far to the left, but the stored price has to cover a fresh pocket of width at most the distance plus one. -/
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

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}
theorem width_one {tight : Bool} (g : Chart δ n D tight) (m : Marked n D z) : width n D z=1 := by
  obtain ⟨x,p,e⟩ := m
  have v := e.second.last
  have q := g.rule e
  have := q.pos
  have := q.endAt
  obtain rfl : x=z+1 := by omega
  exact g.d.maximal v (by have := e.last;omega) e.live
    (fun _ a b => q.sink (by omega) e.lt.le a b)

namespace Payment
variable {tight : Bool} (H : Step δ D u c k j tight)
include H

theorem right_clear (g : ¬Marked (u+1) D z) :
    ¬Marked (u+(u-c)+1) (D.copy c u k j) (old c u z) := by
  rintro ⟨x,p,e⟩
  rcases H.original e with ⟨l,h⟩|⟨t,y,b,q,rfl,rfl,h⟩
  · have r := h.lt
    have a : z<c := by by_contra w;rw [old_of_ge (not_lt.mp w)] at r;omega
    rw [old_of_lt a] at h
    exact g ⟨_,_,h⟩
  obtain rfl := (monotone c u).injective q
  exact g ⟨_,_,h⟩

theorem left_clear (g : ¬Marked (u+1) D z) (v : z<u) :
    ¬Marked (u+(u-c)+1) (D.copy c u k j) z := by
  rintro ⟨x,p,e⟩
  rcases H.original e with ⟨_,h⟩|⟨t,y,b,rfl,rfl,rfl,h⟩
  · exact g ⟨_,_,h⟩
  have r : t<c := by by_contra w;rw [old_of_ge (not_lt.mp w)] at v;omega
  rw [old_of_lt r] at g
  exact g ⟨_,_,h⟩

theorem payer_clear : ¬Marked (u+1) D c := by
  rintro ⟨x,p,e⟩
  have q := H.chart.rule e
  have := q.pos
  rcases (Nat.le_of_lt_succ e.last).lt_or_eq with r|rfl
  · exact H.live.ne' (q.sink (by omega) e.lt.le r H.un)
  have := (H.at_terminal e).1
  omega

theorem left_bound (g : Marked (u+1) D z) :
    width (u+(u-c)+1) (D.copy c u k j) z≤δ+1 := by
  obtain ⟨x,p,e⟩ := g
  have q := H.chart.rule e
  have := q.pos
  have := q.endAt
  have l := e.lt
  have f := e.last
  rcases (Nat.le_of_lt_succ e.last).lt_or_eq with r|rfl
  · have v : z<u+(u-c)+1 := by omega
    have a := H.core.width_pos v
    have b := width_bound v (D.copy c u k j)
    by_contra! h
    exact a.ne' (H.before_edge l r (q.sink (by omega) l.le) (by omega) (by omega))
  have m := (H.at_terminal e).1
  have := width_bound (show z<x+(x-c)+1 by omega) (D.copy c x k j)
  omega

theorem right_one (g : Marked (u+1) D z) :
    width (u+(u-c)+1) (D.copy c u k j) (old c u z)≤1 := by
  obtain ⟨x,p,e⟩ := g
  have h := H.chart.rule e
  have := h.pos
  have := h.endAt
  have b := width_one H.chart (show Marked (u+1) D z from ⟨_,_,e⟩)
  rcases H.sides e with l|l
  · exact (H.right_width e.second (l.trans e.left)).le.trans b.le
  rw [old_of_lt (e.lt.trans l),H.outside_width (e.lt.trans l)
    (h.sink (by omega) e.lt.le (l.trans H.lt) H.un)]
  exact b.le

#print axioms left_bound
end Payment

end Isle
end Twin
end GapStudy.GapNext.Leaf
