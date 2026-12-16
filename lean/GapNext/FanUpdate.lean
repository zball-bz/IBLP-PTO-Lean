import GapNext.FanRoom

/-! The new account is available on the whole prepared table before the terminal trim. -/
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

namespace Account
variable {θ : O} (B : Account (u+1) D θ) (H : Charge D u c k j)
noncomputable section
include H

theorem cases (l : x<u+(u-c)+1) : x<u ∨ ∃z, x=old c u z ∧ z<u+1 := by
  by_cases e : x<u
  · exact .inl e
  have := H.lt
  refine .inr ⟨x-(u-c),?_,by omega⟩
  rw [old_of_ge (by omega)]
  omega

def update (H : Charge D u c k j) : Account (u+(u-c)+1) (D.copy c u k j) θ where
  d := H.next
  tag := B.nextTag c k
  up := by
    intro x a b l p r
    rcases cases H l with v|⟨z,rfl,t⟩
    · rw [Scores.copy,Score.copy_internal v] at r
      rw [nextTag,nextTag,if_pos v,if_pos v]
      exact B.up (v.trans H.un) p r
    rw [Scores.copy,Score.copy_old H.lt le_rfl] at r
    rw [B.tag_old H,B.tag_old H]
    exact B.old_up H t p r
  cap := by
    intro x l
    rcases cases H l with v|⟨z,rfl,t⟩
    · rw [Scores.copy,Score.copy_internal v,nextTag,if_pos v]
      exact B.cap (v.trans H.un)
    rw [B.tag_old H,Scores.copy,Score.copy_old H.lt le_rfl]
    exact (B.old_top H t).trans_lt (B.cap t)
  carry l e v := (B.coherent H l e v).1
  same l e v := (B.coherent H l e v).2
  room := B.open_room H

#print axioms update
end
end Account
end Fan
end GapStudy.GapNext.Leaf

