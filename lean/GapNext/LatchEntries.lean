import GapNext.LatchTen

/-! The two possible later siblings are exactly the only positions at which the interval test needs to be considered. -/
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
set_option maxHeartbeats 2000000

theorem stars (s : Star board 10 x y) :
    (x=0 ∧ y=1) ∨ (x=3 ∧ (y=4 ∨ y=5)) ∨ (x=7 ∧ (y=8 ∨ y=9)) := by
  have v := s.last
  have p := s.hit
  rw [high_read s.lt v,high] at p
  split at p <;> omega

theorem edge (h : x<y) (v : y<10)
    (q : x=3 ∧ y=4 ∨ x=7 ∧ y=8) : Star board 10 x y := by
  refine ⟨h,v,?_⟩
  rw [high_read h v,high,if_pos (by omega)]
  decide

theorem second_col (s : Second 10 board z) : z=5 ∨ z=9 := by
  obtain ⟨a,t,p⟩ := s
  have := p.first.lt
  have := p.lt
  have := stars p.last
  omega

theorem tail (l : 7≤y) (v : y<10) :
    board 0 5 y=0 := by rw [low_read (by omega) v,low];split_ifs <;> omega

theorem main : Core 10 board := by
  refine ⟨scores_valid _ _ _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y e
    have := stars e
    rw [high_read e.lt e.last,high,if_pos (by omega)]
  · intro x y e
    rw [low_read le_rfl e.last,low_read le_rfl (e.lt.trans e.last)]
    rcases stars e with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> rfl
  · intro x y p q r t f g
    rw [low_read p.le q,low] at r
    rw [low_read f.le (g.trans q),low]
    split_ifs at * <;> omega
  · intro x y e b l v
    have := stars e
    rw [low_read l.le v,low]
    split_ifs <;> omega
  · intro x y e t a b _
    have v := e.last
    have r := stars e
    refine ⟨edge a (b.trans v) (by omega),?_,fun _ _ => by omega⟩
    rw [low_read le_rfl (e.lt.trans v),low]
    split_ifs <;> omega
  · intro x y e l t a b
    have := stars e
    rw [low_read le_rfl (e.lt.trans e.last),low] at l
    have y1 : y=x+1 := by split_ifs at l <;> omega
    exact (show t=y by omega).symm ▸ e
  intro x y e l b f v p
  have := stars e
  rw [low_read le_rfl (e.lt.trans e.last),low] at l
  have y1 : y=1 := by split_ifs at l <;> omega
  subst y
  rw [low_read f.le v] at p
  change 0 < (if b=1 then 2 else if b=2 then 1 else 0) at p
  have h : b=2 := by
    by_contra h
    rw [if_neg f.ne',if_neg h] at p
    omega
  subst b
  refine ⟨rfl,?_⟩
  intro z f q
  rw [low_read f.le q]
  change (if z=2 then 2 else 0)=0
  rw [if_neg f.ne']

#print axioms main
end Ten
end Latch
end Twin
end GapStudy.GapNext.Leaf
