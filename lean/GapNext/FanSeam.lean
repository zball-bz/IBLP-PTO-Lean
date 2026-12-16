import GapNext.FanEqual

/-! A low seam can use only a strict lower row of its payer. A high seam can also use the final row, and then its sender is exactly the payer. -/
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

theorem seam (a : c≤x) (l : x<u) (r : i≤Score.seam (D 0) c u k j 0 x y) :
    i ≤ D 0 c c ∧ i ≤ D 0 c x ∧ i ≤ D 0 c y ∧ (i=D 0 c c → x=c ∧ 0<k) := by
  have h := H.sep.low.same_le a l.le H.un
  have f := H.sep.low.bound H.lt H.un
  have v := H.sep.low.diag (H.lt.trans H.un)
  have t : i≤ D 0 x u := r.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s : i≤Score.updated (D 0) c u k 0 c y := r.trans (min_le_right _ _)
  unfold Score.updated at s
  rcases Nat.eq_zero_or_pos k with rfl|w
  · have z : i≤j := r.trans ((min_le_left _ _).trans (min_le_left _ _))
    have := H.fee
    split at s <;> omega
  rw [H.sep.full (H.higher w)] at h
  have p : i≤D 0 c c := by
    rcases Nat.eq_zero_or_pos i with rfl|z
    · omega
    obtain rfl := H.only_source w a l (z.trans_le t)
    exact t.trans f
  exact ⟨p,by omega,by split at s <;> omega,fun g => ⟨H.only_source w a l (by omega),w⟩⟩

theorem source_tag (a : c≤x) (l : x<u) (r : i≤Score.seam (D 0) c u k j 0 x y) :
    B.tag x i=B.tag c i := by
  have q := seam H a l r
  rcases q.1.lt_or_eq with h|h
  · exact B.same a (l.trans H.un) q.2.1 h
  rw [(q.2.2.2 h).1]

theorem seam_coherent (a : c≤x) (l : x<u) (b : c≤y) (v : y<u+1)
    (r : i≤Score.seam (D 0) c u k j 0 x y) :
    B.oldTag c k y i≤B.tag x i ∧
    (i<D 0 x x → B.oldTag c k y i=B.tag x i) := by
  have q := seam H a l r
  have w := B.old_coherent H b v (show i ≤ Score.updated (D 0) c u k 0 c y from
    r.trans (min_le_right _ _))
  rw [B.source_tag H a l r]
  rcases q.1.lt_or_eq with e|e
  · rw [B.fixed e c] at w
    exact ⟨w.1,fun _ => w.2 (e.trans_le Score.updated_ge)⟩
  obtain ⟨rfl,z⟩ := q.2.2.2 e
  exact ⟨w.1.trans (B.old_le H le_rfl (H.lt.trans H.un) (e.le.trans Score.updated_ge) |>.trans_eq (congrArg (B.tag x) e.symm)),
    fun h => False.elim (h.ne e)⟩

theorem coherent (l : x≤y) (v : y<u+(u-c)+1) (r : i≤D.copy c u k j 0 x y) :
    B.nextTag c k y i≤B.nextTag c k x i ∧
    (i<D.copy c u k j 0 x x → B.nextTag c k y i=B.nextTag c k x i) := by
  unfold Scores.copy at r ⊢
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at v
  rcases Neighbour.rect l H.lt H.un v with e|⟨a,b,rfl,rfl,t,w⟩|⟨b,rfl,p,q,d,w⟩
  · rw [Score.copy_internal e] at r
    rw [nextTag,nextTag,if_pos e,if_pos (l.trans_lt e),Score.copy_internal (l.trans_lt e)]
    exact B.basic l (e.trans H.un) r
  · rw [Score.copy_old H.lt t] at r
    rw [B.tag_old H,B.tag_old H,Score.copy_old H.lt le_rfl]
    exact B.old_coherent H t w r
  rw [Score.copy_cross H.lt p q d] at r
  rw [B.tag_old H,nextTag,if_pos q,Score.copy_internal q]
  exact B.seam_coherent H p q d w r

#print axioms coherent
end
end Account
end Fan
end GapStudy.GapNext.Leaf

