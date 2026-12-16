import GapNext.LeafShift

/-! Shared labels survive both the full-branch shift and the new seam. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Bank
variable {θ : O} (B : Bank n D θ)
noncomputable section

theorem cut_share (h : Pay D n c u k j) (t : x ≤ y) (l : y < n) (r : i ≤ D 0 x y) :
    B.cutTag c u k x i=B.cutTag c u k y i := by
  unfold cutTag
  by_cases e : i=D 0 c c
  · simp only [h.d.low.branch_iff t l (e ▸ r : D 0 c c ≤ D 0 x y),B.share t l r]
  rw [if_neg (fun p => e p.2),if_neg (fun p => e p.2),B.share t l r]

theorem old_share (h : Pay D n c u k j) (t : x ≤ y) (l : y < n)
    (r : i ≤ Score.updated (D 0) c u k 0 x y) :
    B.oldTag c u k x i=B.oldTag c u k y i := by
  unfold oldTag
  unfold Score.updated at r
  by_cases e : D 0 c c < i
  · have z : D 0 c c ≤ D 0 x y := by split at r <;> omega
    simp only [h.d.low.branch_iff t l z]
    split
    · next p =>
      rw [h.d.rise (h.higher p.1.1)] at r
      exact B.share t l (by split at r <;> omega)
    next g =>
    exact B.cut_share h t l (by
      rw [if_neg (fun p => g ⟨(h.d.low.branch_iff t l z).mp p.1,e⟩)] at r
      exact r)
  rw [if_neg (fun p => e p.2),if_neg (fun p => e p.2)]
  exact B.cut_share h t l (by split at r <;> omega)

theorem seam_at (h : Pay D n c u k j) (a : c ≤ x) (q : x < u)
    (r : i ≤ Score.seam (D 0) c u k j 0 x y) :
    i ≤ D 0 c x ∧ i ≤ D 0 c c := by
  have g : i ≤ D 0 c u := by
    unfold Score.seam Score.cap at r
    rcases Nat.eq_zero_or_pos k with rfl|v
    · have f := h.fee
      simp at r
      omega
    rcases a.lt_or_eq with l|rfl
    · rw [h.d.leaf (h.higher v) l q.le le_rfl q h.un] at r
      omega
    omega
  have := h.d.low.same_le a q.le h.un
  have := h.d.low.bound h.cu h.un
  unfold Score.seam at r
  omega

theorem seam_share (h : Pay D n c u k j) (a : c ≤ x) (q : x < u)
    (r : i ≤ Score.seam (D 0) c u k j 0 x y) :
    B.cutTag c u k x i=B.oldTag c u k c i := by
  have w := seam_at h a q r
  rw [oldTag,if_neg (fun t => w.2.not_gt t.2),B.cut_share h a (q.trans h.un) w.1]

theorem share_next (h : Pay D n c u k j) (t : x ≤ y) (l : y < fresh n c u)
    (r : i ≤ D.copy c u k j 0 x y) :
    B.nextTag c u k x i=B.nextTag c u k y i := by
  unfold Scores.copy at r
  rcases Neighbour.rect t h.cu h.un l with q|⟨v,w,rfl,rfl,a,b⟩|⟨w,rfl,b,m,d,f⟩
  · rw [Score.copy_internal q] at r
    rw [nextTag,nextTag,if_pos (t.trans_lt q),if_pos q]
    exact B.cut_share h t (q.trans h.un) r
  · rw [Score.copy_old h.cu a] at r
    rw [B.tag_old h,B.tag_old h]
    exact B.old_share h a b r
  rw [Score.copy_cross h.cu b m d] at r
  rw [B.tag_old h,nextTag,if_pos m,B.seam_share h b m r]
  exact B.old_share h d f (r.trans (min_le_right _ _))

#print axioms share_next
end
end Bank
end GapStudy.GapNext.Leaf

