import GapNext.IsleLaw

/-! Any terminal exception is paid by its own root. A payment to a later terminal cannot split the interior of a sealed segment. -/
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
namespace Step
variable {tight : Bool} (H : Step δ D u c k j tight)
include H

theorem bottom_only (s : Second (u+1) D z) (l : c≤z) (q : z<u) (v : 0<D 0 z u) :
    k=0 := by
  rcases l.lt_or_eq with p|rfl
  · exact Nat.eq_zero_of_not_pos fun e => v.ne' (H.d.no_third s (H.higher e) p q)
  obtain ⟨_,_,g⟩ := s
  exact (H.child g.last).1

theorem at_terminal (e : Hazard (u+1) D z u p) : c=p ∧ k=0 ∧ j=1 := by
  have g := H.chart.rule e
  have l := H.lt
  have w := g.pos
  obtain rfl := H.bottom_only e.second (by omega) e.lt e.live
  have v := H.fee
  have f : 0<j := Nat.pos_of_ne_zero fun h => by
    have := H.bottom rfl h
    have := g.hi
    omega
  have q : Hazard (u+1) D z u c := ⟨e.second,e.lt,e.last,e.live,by omega,by omega⟩
  have f := H.chart.rule q
  rw [f.span l.le le_rfl] at v
  exact ⟨H.chart.unique e q,rfl,by omega⟩

theorem sides (e : Hazard (u+1) D z x p) : c≤p ∨ x<c := by
  have g := H.chart.rule e
  rcases (Nat.le_of_lt_succ e.last).lt_or_eq with f|rfl
  · rcases le_or_gt c p with h|h
    · exact .inl h
    exact .inr (lt_of_not_ge (fun a => H.live.ne' (g.sink h a f H.un)))
  exact .inl (H.at_terminal e).1.le

theorem lower_cap (e : Hazard (u+1) D z x c) : k=0 ∧ j≤1 := by
  have g := H.chart.rule e
  have t := Nat.le_of_lt_succ e.last
  obtain rfl : k=0 :=
    Nat.eq_zero_of_not_pos fun p => (H.higher p).hit.ne' (g.roof t H.un)
  have q := H.fee.trans (H.d.low.bound H.lt H.un)
  rw [g.span le_rfl (e.left.trans e.lt.le)] at q
  exact ⟨rfl,by omega⟩

theorem cross (s : Second (u+1) D z) (a : c≤z) (f : z<u) (b : c≤y) (v : y<u+1)
    (p : 0<D.copy c u k j 0 z (old c u y)) : Hazard (u+1) D z u c := by
  have l := H.across f b v p
  obtain rfl := H.bottom_only s a f l
  rw [Scores.copy,Score.copy_cross H.lt a f b,Score.seam] at p
  have g : 0<j := p.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  exact ⟨s,f,H.un,l,a,(Nat.succ_lt_succ g).trans_le H.fee⟩

theorem guard (s : Second (u+1) D z) (a : c≤z) (h : 0<k) : 1<D 0 c c := by
  rcases a.lt_or_eq with l|rfl
  · exact H.d.no_bud (H.higher h) l (Nat.le_of_lt_succ s.last) s
  obtain ⟨_,_,q⟩ := s
  exact (h.ne (H.child q.last).1.symm).elim

theorem wide_original (s : Second (u+1) D z) (a : p≤z)
    (w : 1<Score.updated (D 0) c u k 0 p x) : 1<D 0 p x := by
  unfold Score.updated at w
  split at w
  · next t => exact (H.guard s (t.1.2.1.trans a) t.1.1).trans_le t.2
  exact w

#print axioms at_terminal
end Step

end Isle
end Twin
end GapStudy.GapNext.Leaf
