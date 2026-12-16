import GapNext.FanRule

/-! Relocation of separated upper stars by a terminal charge. -/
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
theorem high_primary (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    (y < u ∧ Star D (u+1) x y) ∨
    (∃ v w, x=old c u v ∧ y=old c u w ∧ Star D (u+1) v w) := by
  have q := s.hit
  unfold Scores.copy at q
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at s
  rcases Neighbour.rect s.lt.le H.lt H.un s.last with l|⟨v,w,rfl,rfl,a,b⟩|⟨w,rfl,b,m,d,_⟩
  · rw [Score.copy_internal l] at q
    exact .inl ⟨l,s.lt,l.trans H.un,q⟩
  · rw [Score.copy_old H.lt a,Score.updated_above (Nat.le_of_lt_succ H.tier)] at q
    exact .inr ⟨_,_,rfl,rfl,(monotone c u).lt_iff_lt.mp s.lt,b,q⟩
  rw [Score.copy_cross H.lt b m d, Score.seam, H.up_cap,Nat.zero_min,Nat.zero_min] at q
  exact (lt_irrefl _ q).elim

theorem preimage (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    Star D (u+1) (orig c u x) (orig c u y) := by
  rcases H.high_primary s with ⟨l,q⟩ |⟨v,w,rfl,rfl,q⟩
  · rwa [orig_before l,orig_before (s.lt.trans l)]
  rwa [orig_old H.lt,orig_old H.lt]

theorem only_one (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    D.copy c u k j 1 x y = 1 := by
  unfold Scores.copy
  rcases H.high_primary s with ⟨l,q⟩|⟨v,w,rfl,rfl,q⟩
  · rw [Score.copy_internal l,H.sep.cap q]
  rw [Score.copy_old H.lt q.lt.le,Score.updated_above (Nat.le_of_lt_succ H.tier),H.sep.cap q]

theorem height_shift (v : x < u+1) :
    D.copy c u k j 0 (old c u x) (old c u x) =
      if Score.branch (D 0) c k 0 x then D 0 x x+1 else D 0 x x := by
  rw [Scores.copy,Score.copy_old H.lt le_rfl,Score.updated]
  by_cases e : Score.branch (D 0) c k 0 x
  · have a : D 0 c c ≤ D 0 x x := by
      rcases e.2.1.lt_or_eq with l|rfl
      · exact e.2.2.trans (H.sep.low.strict l v).le
      exact le_rfl
    rw [if_pos ⟨e,a⟩,if_pos e,H.sep.rise (H.higher e.1)]
    omega
  rw [if_neg (fun k => e k.1),if_neg e]

theorem rise (s : Star (D.copy c u k j) (u+(u-c)+1) x y) :
    D.copy c u k j 0 y y = D.copy c u k j 0 x x+1 := by
  rcases H.high_primary s with ⟨l,q⟩|⟨v,w,rfl,rfl,q⟩
  · rw [Scores.copy,Score.copy_internal l,Score.copy_internal (s.lt.trans l),H.sep.rise q]
  rw [H.height_shift q.last,H.height_shift (q.lt.trans q.last),H.sep.rise q]
  have l := H.tier_iff q
  split_ifs <;> first | rfl | tauto

#print axioms rise
end Charge
end Fan
end GapStudy.GapNext.Leaf

