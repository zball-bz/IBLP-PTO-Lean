import GapNext.FanAccount

/-! A moved full branch gains a fresh row immediately above the preceding price. No price on the left copy changes. -/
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

abbrev endRow (D : Scores) (c u k x : ℕ) := Score.updated (D 0) c u k 0 x x

theorem new_height (l : x<u+1) :
    endRow D c u k x=if Score.branch (D 0) c k 0 x then D 0 x x+1 else D 0 x x := by
  rw [←H.height_shift l,Scores.copy,Score.copy_old H.lt le_rfl]

theorem level (l : x<u+1) (r : Score.branch (D 0) c k 0 x) :
    D 0 c c≤D 0 x x := by
  rcases r.2.1.lt_or_eq with t|rfl
  · exact r.2.2.trans (H.sep.low.strict t l).le
  exact le_rfl

theorem old_up (l : x<u+1) (m : i<t) (v : t ≤ endRow D c u k x) :
    B.oldTag c k x i<B.oldTag c k x t := by
  rw [new_height H l] at v
  by_cases f : Score.branch (D 0) c k 0 x
  · rw [if_pos f] at v
    rw [oldTag,oldTag,if_pos f,if_pos f]
    have a := level H l f
    rcases lt_trichotomy t (D 0 c c) with h|h|h
    · rw [if_pos h,if_pos (m.trans h)]
      exact B.up l m (h.le.trans a)
    · subst t
      rw [if_pos m,if_neg (lt_irrefl _),if_pos rfl]
      exact (B.le l (show i≤D 0 c c-1 by omega) (by omega)).trans_lt
        (lt_add_of_pos_right _ one_pos)
    rw [if_neg h.not_gt,if_neg h.ne']
    rcases lt_trichotomy i (D 0 c c) with w|w|w
    · rw [if_pos w]
      exact B.up l (by omega) (by omega)
    · subst i
      rw [if_neg (lt_irrefl _),if_pos rfl]
      exact (B.earlier_lt H f l).trans_le (B.le l (by omega) (by omega))
    rw [if_neg w.not_gt,if_neg w.ne']
    exact B.up l (by have := H.sep.low.diag (H.lt.trans H.un);omega) (by omega)
  rw [if_neg f] at v
  rw [oldTag,oldTag,if_neg f,if_neg f]
  exact B.up l m v

theorem old_top (l : x<u+1) : B.oldTag c k x (endRow D c u k x) = B.tag x (D 0 x x) := by
  rw [new_height H l]
  by_cases f : Score.branch (D 0) c k 0 x
  · have v := level H l f
    rw [if_pos f,oldTag,if_pos f,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  rw [if_neg f,oldTag,if_neg f]

theorem old_le (l : x≤y) (v : y<u+1) (r : i ≤ Score.updated (D 0) c u k 0 x y) :
    B.oldTag c k x i ≤ B.tag x (D 0 x y) := by
  have f := H.sep.low.bound_le l v
  have q := l.trans_lt v
  unfold Score.updated at r
  rw [oldTag]
  split
  · next p =>
    rw [H.sep.rise (H.higher p.1)] at r
    split
    · exact B.le q (by split at r <;> omega) f
    split
    · exact (B.earlier_lt H p q).le.trans (B.le q (by split at r <;> omega) f)
    exact B.le q (by split at r <;> omega) f
  next z =>
  rw [if_neg (fun p => z p.1)] at r
  exact B.le q r f

#print axioms old_up
#print axioms old_le
end
end Account
end Fan
end GapStudy.GapNext.Leaf

