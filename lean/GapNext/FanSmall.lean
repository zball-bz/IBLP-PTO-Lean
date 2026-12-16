import GapNext.FanChild

/-! Any surviving child of a height-one copy retains its intervening siblings. -/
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

theorem inside (s : Star D (u+1) x y) (l : y<u) :
    Star (D.copy c u k j) (u+(u-c)+1) x y := by
  have := H.lt
  refine ⟨s.lt,by omega,?_⟩
  rw [Scores.copy,Score.copy_internal l]
  exact s.hit

theorem shifted (s : Star D (u+1) x y) :
    Star (D.copy c u k j) (u+(u-c)+1) (old c u x) (old c u y) := by
  have v := s.last
  refine ⟨monotone c u s.lt,by unfold old;split <;> omega,?_⟩
  rw [Scores.copy,Score.copy_old H.lt s.lt.le,Score.updated_above (Nat.le_of_lt_succ H.tier)]
  exact s.hit

theorem was_small (s : Star D (u+1) x y) (l : D.copy c u k j 0 (old c u x) (old c u x)=1) :
    D 0 x x=1 ∧ ¬Score.branch (D 0) c k 0 x := by
  have t := H.sep.low.diag (s.lt.trans s.last)
  rw [H.height_shift (s.lt.trans s.last)] at l
  split at l
  · omega
  exact ⟨l,by assumption⟩

theorem small (s : Star (D.copy c u k j) (u+(u-c)+1) x y) (l : D.copy c u k j 0 x x=1)
    (f : x<a) (q : a≤y) : Star (D.copy c u k j) (u+(u-c)+1) x a := by
  have cu := H.lt
  rcases H.high_primary s with ⟨w,p⟩|⟨i,z,rfl,rfl,p⟩
  · rw [Scores.copy,Score.copy_internal (p.lt.trans w)] at l
    exact H.inside (H.sep.small p l f q) (q.trans_lt w)
  have t := (H.was_small p l).1
  by_cases b : a<c
  · rw [←old_of_lt (u:=u) b] at f q ⊢
    exact H.shifted (H.sep.small p t ((monotone c u).lt_iff_lt.mp f)
      ((monotone c u).le_iff_le.mp q))
  rcases lt_or_ge a u with h|h
  · have e : i<c := by by_contra g;rw [old_of_ge (not_lt.mp g)] at f;omega
    have d : c≤z := by by_contra g;rw [old_of_lt (not_le.mp g)] at q;omega
    obtain ⟨rfl,_,_⟩ := H.forced p e d
    have y := (H.sep.last p t cu H.un H.live).1
    rw [show a=c by omega,old_of_lt e]
    exact H.inside p cu
  let b := a-(u-c)
  have g : c≤b := by unfold b;omega
  have e : a=old c u b := by rw [old_of_ge g];unfold b;omega
  rw [e] at f q ⊢
  exact H.shifted (H.sep.small p t ((monotone c u).lt_iff_lt.mp f)
    ((monotone c u).le_iff_le.mp q))

#print axioms small
end Charge
end Fan
end GapStudy.GapNext.Leaf

