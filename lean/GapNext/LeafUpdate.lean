import GapNext.LeafShare

/-! An invariant reserve for every finite sequence of legal preparations. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Bank
variable {θ : O} (B : Bank n D θ)
noncomputable section

theorem old_le (h : Pay D n c u k j) (a : x ≤ y) (l : y < n)
    (r : i ≤ Score.updated (D 0) c u k 0 x y) :
    B.oldTag c u k x i ≤ B.tag x (D 0 x y) := by
  have valid := h.d.low.bound_le a l
  unfold oldTag
  unfold Score.updated at r
  split
  · next p =>
    rw [h.d.rise (h.higher p.1.1)] at r
    exact B.le (a.trans_lt l) (by split at r <;> omega) valid
  next w =>
  apply (B.cut_le h (a.trans_lt l) _).trans
  apply B.le (a.trans_lt l) _ valid
  split at r
  · next p =>
    exact le_of_not_gt fun v => w ⟨p.1,p.2.trans_lt v⟩
  exact r

theorem tag_cap (l : x < n) (r : i ≤ D 0 x x) : B.tag x i < θ :=
  (B.le l r le_rfl).trans_lt (B.cap l)

theorem range_cases (h : Pay D n c u k j) (l : x < fresh n c u) :
    x < u ∨ ∃ z, x=old c u z ∧ z < n := by
  by_cases e : x < u
  · exact .inl e
  have := h.cu
  unfold fresh at l
  refine .inr ⟨x-(u-c),?_,by omega⟩
  rw [old_of_ge (by omega)]
  omega

def update (h : Pay D n c u k j) : Bank (fresh n c u) (D.copy c u k j) θ where
  toColors := B.toColors.raise h
  tag := B.nextTag c u k
  up := by
    intro x a b l p r
    rcases range_cases h l with v|⟨z,rfl,t⟩
    · rw [Scores.copy,Score.copy_internal v] at r
      rw [nextTag,nextTag,if_pos v,if_pos v]
      exact B.cut_up h (v.trans h.un) p r
    rw [Scores.copy,Score.copy_old h.cu le_rfl] at r
    rw [B.tag_old h,B.tag_old h]
    exact B.old_up h t p r
  cap := by
    intro x l
    rcases range_cases h l with v|⟨z,rfl,t⟩
    · rw [Scores.copy,Score.copy_internal v,nextTag,if_pos v]
      exact (B.cut_le h (v.trans h.un) _).trans_lt (B.cap (v.trans h.un))
    rw [B.tag_old h,Scores.copy,Score.copy_old h.cu le_rfl]
    change B.oldTag c u k z (final D c u k z)<θ
    rw [B.top_label h t]
    exact B.cap t
  room := by
    intro x l
    rcases range_cases h l with v|⟨z,rfl,t⟩
    · rw [Scores.copy,Score.copy_internal v,nextTag,nextTag,if_pos v,if_pos v,
        B.toColors.count_left h v]
      exact B.cut_room h (v.trans h.un)
    rw [Scores.copy,Score.copy_old h.cu le_rfl,B.tag_old h,B.tag_old h,B.toColors.count_old h]
    exact B.old_room h t
  share := B.share_next h

#print axioms update
end
end Bank
end GapStudy.GapNext.Leaf

