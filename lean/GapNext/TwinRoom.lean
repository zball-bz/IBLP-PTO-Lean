import GapNext.TwinSeam

/-! The inserted row exactly covers the mass of every still active child on a full edge across the new seam. -/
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

variable {G : Book}
namespace Account
variable {θ : O} (B : Account G (u+1) D θ) (H : Billing G D u c k j)
noncomputable section
include H

theorem old_full (l : a≤x) (v : x<u+1)
    (g : Score.updated (D 0) c u k 0 a x=endRow D c u k a) :
    Score.Full (D 0) (u+1) a x := by
  refine ⟨l,v,?_⟩
  have q := H.d.low.bound_le l v
  rw [new_height H (l.trans_lt v),Score.updated] at g
  split at g
  · next w =>
    rw [if_pos w.1,H.d.rise (H.higher w.1.1)] at g
    omega
  split at g <;> omega

theorem old_room (l : a≤x) (v : x<u+1)
    (g : Score.updated (D 0) c u k 0 a x=endRow D c u k a)
    (z : Pressure (u+(u-c)+1) (D.copy c u k j) (old c u a) (old c u x) t) :
    B.oldTag c k x (endRow D c u k a-1)+
    ω ^ (G.mass (u+(u-c)+1) (D.copy c u k j) (old c u a) t) ≤ B.oldTag c k x (endRow D c u k a) := by
  have e := old_full H l v g
  obtain ⟨i,p,d⟩ := H.pull_old B.fit z
  have q := (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone d)).trans (B.room e p)
  rw [new_height H (l.trans_lt v)]
  by_cases f : Score.branch (D 0) c k 0 a
  · have p := level H (l.trans_lt v) f
    have w := (H.d.low.branch_iff l v (p.trans_eq e.score.symm)).mp f
    rw [if_pos f,Nat.add_sub_cancel,oldTag,oldTag,if_pos w,if_pos w,
      if_neg (show ¬ D 0 a a+1<D 0 c c by omega),if_neg (show D 0 a a+1≠D 0 c c by omega),
      Nat.add_sub_cancel,if_neg (not_lt.mpr p)]
    rcases p.lt_or_eq with r|r
    · rw [if_neg r.ne']
      exact q
    rw [←r,if_pos rfl]
    exact B.earlier_room H w v (by rwa [r])
  rw [if_neg f]
  rcases lt_or_ge (D 0 a a) (D 0 c c) with t|t
  · rw [B.fixed (show D 0 a a-1<D 0 c c by omega),B.fixed t]
    exact q
  have w := mt (H.d.low.branch_iff l v (t.trans_eq e.score.symm)).mpr f
  rw [oldTag,oldTag,if_neg w,if_neg w]
  exact q

theorem crossed (a : c≤x) (l : x<u) (b : c≤y)
    (e : Score.Full (D.copy c u k j 0) (u+(u-c)+1) x (old c u y)) :
    x=c ∧ 0<k := by
  have p := e.score
  rw [Scores.copy,Score.copy_cross H.lt a l b,Score.copy_internal l] at p
  have q := seam H a l p.ge
  rcases a.lt_or_eq with h|rfl
  · exact False.elim ((H.d.low.strict h (l.trans H.un)).not_ge q.2.1)
  exact ⟨rfl,(q.2.2.2 rfl).2⟩

theorem open_room (e : Score.Full (D.copy c u k j 0) (u+(u-c)+1) a x)
    (z : Pressure (u+(u-c)+1) (D.copy c u k j) a x t) :
    B.nextTag c k x (D.copy c u k j 0 a a-1)+
    ω ^ (G.mass (u+(u-c)+1) (D.copy c u k j) a t) ≤ B.nextTag c k x (D.copy c u k j 0 a a) := by
  have g := e.score
  have v := e.valid
  have l := e.le
  unfold Scores.copy at g ⊢
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at v
  rcases Neighbour.rect l H.lt H.un v with f|⟨b,d,rfl,rfl,w,p⟩|⟨b,rfl,w,p,q,r⟩
  · rw [Score.copy_internal f,Score.copy_internal (l.trans_lt f)] at g
    rw [Score.copy_internal (l.trans_lt f),nextTag,nextTag,if_pos f,if_pos f]
    obtain ⟨_,p,s⟩ := H.pull_before B.fit l f z
    exact (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone s)).trans
      (B.room ⟨l,f.trans H.un,g⟩ p)
  · rw [Score.copy_old H.lt w,Score.copy_old H.lt le_rfl] at g
    rw [Score.copy_old H.lt le_rfl,B.tag_old H,B.tag_old H]
    exact B.old_room H w p g z
  obtain ⟨rfl,h⟩ := crossed H w p q e
  have P := H.pivot q r h z
  have f := G.fee_eq H.d P
  rw [Score.copy_internal p,B.tag_old H,B.tag_old H]
  have s : Score.branch (D 0) a k 0 b := by
    have m := seam H w p (show D 0 a a≤Score.seam (D 0) a u k j 0 a b by
      rw [Score.copy_cross H.lt w p q,Score.copy_internal p] at g; exact g.ge)
    exact ⟨h,q,m.2.2.1⟩
  have d := H.d.low.diag (p.trans H.un)
  rw [B.fixed (by omega : D 0 a a-1<D 0 a a),oldTag,if_pos s,if_neg (lt_irrefl _),if_pos rfl,
    earlier,f,H.zero h,show k=1 by have := H.tier;omega]
  exact le_rfl

#print axioms open_room
end
end Account

end Twin
end GapStudy.GapNext.Leaf
