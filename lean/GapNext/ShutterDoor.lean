import GapNext.ShutterSorted

/-! At the boundary of a sealed prefix every low crossing from inside would force a first-row payment to a column of height at least three. -/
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
namespace Action
variable (H : Action D u c k j)
include H

theorem pivot (t : Seal (u+1) D p b) (l : b≤u) : c≤p ∨ b≤c := by
  rcases le_or_gt c p with d|d
  · exact .inl d
  right
  by_contra! f
  obtain ⟨_,r,v⟩ := t.stop d f l H.un H.live
  rcases Nat.eq_zero_or_pos k with rfl|q
  · have := H.bottom rfl (show j=0 from by have := H.fee;omega)
    omega
  have r' := H.d.rise (H.higher q)
  rw [H.d.full (H.higher q)] at r
  omega

theorem lower (s : Second (u+1) D z) (l : c≤z) (q : z<u) (v : 0<D 0 z u) :
    k=0 := by
  rcases l.lt_or_eq with p|rfl
  · exact Nat.eq_zero_of_not_pos fun e => v.ne' (H.d.no_third s (H.higher e) p q)
  obtain ⟨_,_,g⟩ := s
  exact (H.child g.last).1

theorem large (s : Second (u+1) D z) (a : c≤z) (h : 0<k) : 1<D 0 c c := by
  rcases a.lt_or_eq with l|rfl
  · exact H.d.no_bud (H.higher h) l (Nat.le_of_lt_succ s.last) s
  obtain ⟨_,_,q⟩ := s
  exact (h.ne (H.child q.last).1.symm).elim

theorem source (s : Second (u+1) D z) (a : p≤z)
    (w : 1<Score.updated (D 0) c u k 0 p x) : 1<D 0 p x := by
  unfold Score.updated at w
  split at w
  · next t => exact (H.large s (t.1.2.1.trans a) t.1.1).trans_le t.2
  exact w

theorem token (s : Second (u+1) D z) (a : c≤z) (f : z<u) (b : c≤y) (v : y<u+1)
    (p : 0<D.copy c u k j 0 z (old c u y)) : k=0 ∧ j=1 ∧ D 0 c c=2 := by
  have l := H.across f b v p
  obtain rfl := H.lower s a f l
  rw [Scores.copy,Score.copy_cross H.lt a f b,Score.seam] at p
  have g : 0<j := p.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h := (H.dry.dry (p:=c) ⟨s,f,H.un,l,a,(Nat.succ_lt_succ g).trans_le H.fee⟩).1
  have := H.fee.trans (H.d.low.bound H.lt H.un)
  exact ⟨rfl,by omega,h⟩

theorem frozen (e : Hazard (u+1) D z x p) :
    D.copy c u k j 0 (old c u p) (old c u p)=2 := by
  obtain ⟨h,b,g,t⟩ := H.dry.dry e
  rw [Scores.copy,Score.copy_old H.lt le_rfl,Score.updated]
  split
  · next s =>
    rcases s.1.2.1.lt_or_eq with l|rfl
    · have := H.large e.second (l.le.trans e.left) s.1.1
      have := s.1.2.2
      have := H.d.low.strict l (e.left.trans_lt e.second.last)
      omega
    exact ((H.higher s.1.1).hit.ne' (t.roof (g.trans (Nat.le_of_lt_succ e.last)) H.un)).elim
  exact h

#print axioms frozen
end Action
end Shutter
end Twin
end GapStudy.GapNext.Leaf
