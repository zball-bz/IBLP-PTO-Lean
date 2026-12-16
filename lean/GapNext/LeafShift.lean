import GapNext.LeafCosts

/-! The new row lies strictly between adjacent labels. The allowance remains
valid throughout the moved branch, including at a hub with further children. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Bank
variable {θ : O} (B : Bank n D θ)
noncomputable section

def final (D : Scores) (c u k x : ℕ) := Score.updated (D 0) c u k 0 x x

theorem top_eq (h : Pay D n c u k j) (l : x < n) :
    final D c u k x = if Score.branch (D 0) c k 0 x then D 0 x x+1 else D 0 x x := by
  rw [←h.height_shift l,Scores.copy,Score.copy_old h.cu le_rfl]
  rfl

theorem old_up (h : Pay D n c u k j) (l : x < n) (a : i < t) (r : t ≤ final D c u k x) :
    B.oldTag c u k x i < B.oldTag c u k x t := by
  rw [top_eq h l] at r
  by_cases f : Score.branch (D 0) c k 0 x
  · rw [if_pos f] at r
    have e := h.d.low.diag (h.cu.trans h.un)
    by_cases z : t≤D 0 c c
    · rw [oldTag,oldTag,if_neg (by omega),if_neg (by omega)]
      exact B.cut_up h l a (by
        rcases f.2.1.lt_or_eq with m|rfl
        · exact z.trans (f.2.2.trans (h.d.low.strict m l).le)
        exact z)
    rw [oldTag,oldTag,if_pos (show Score.branch (D 0) c k 0 x ∧ D 0 c c < t from ⟨f,by omega⟩)]
    split
    · exact B.up l (by omega) (by omega)
    next n =>
    have w : i ≤ D 0 c c := le_of_not_gt fun e => n ⟨f,e⟩
    refine lt_of_lt_of_le ?_ (B.le l (show D 0 c c ≤ t-1 by omega) (by omega))
    rw [cutTag]
    split
    · exact B.slot_hi h f l
    next g =>
    exact B.up l (w.lt_of_ne fun a => g ⟨f,a⟩) (by omega)
  rw [if_neg f] at r
  simp only [oldTag,cutTag,f,false_and,if_false]
  exact B.up l a r

theorem top_label (h : Pay D n c u k j) (l : x < n) :
    B.oldTag c u k x (final D c u k x)= B.tag x (D 0 x x) := by
  rw [top_eq h l]
  by_cases f : Score.branch (D 0) c k 0 x
  · have p : D 0 c c ≤ D 0 x x := by
      rcases f.2.1.lt_or_eq with e|rfl
      · exact f.2.2.trans (h.d.low.strict e l).le
      exact le_rfl
    rw [if_pos f,oldTag,if_pos ⟨f,Nat.lt_succ_of_le p⟩,Nat.add_sub_cancel]
  simp [oldTag,cutTag,f]

theorem old_room (h : Pay D n c u k j) (l : x < n) :
    B.oldTag c u k x (final D c u k x-1) + block (B.count x) ≤
      B.oldTag c u k x (final D c u k x) := by
  rw [B.top_label h l,top_eq h l]
  by_cases f : Score.branch (D 0) c k 0 x
  · rw [if_pos f,Nat.add_sub_cancel,oldTag]
    rcases f.2.1.lt_or_eq with t|rfl
    · rw [if_pos ⟨f,f.2.2.trans_lt (h.d.low.strict t l)⟩]
      exact B.room l
    rw [if_neg (by omega),cutTag,if_pos ⟨f,rfl⟩]
    exact B.split_stays (h.higher f.1)
  simp only [oldTag,cutTag,f,false_and,if_false]
  exact B.room l

#print axioms top_label
#print axioms old_room
end
end Bank
end GapStudy.GapNext.Leaf

