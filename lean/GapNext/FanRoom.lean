import GapNext.FanSeam

/-! The barrier resolves the final-row case. Every full edge still exposed to future high payments retains an interval of length ω. -/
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

theorem old_full (l : a≤x) (v : x<u+1)
    (g : Score.updated (D 0) c u k 0 a x=endRow D c u k a) :
    Score.Full (D 0) (u+1) a x := by
  refine ⟨l,v,?_⟩
  have q := H.sep.low.bound_le l v
  rw [new_height H (l.trans_lt v),Score.updated] at g
  split at g
  · next w =>
    rw [if_pos w.1,H.sep.rise (H.higher w.1.1)] at g
    omega
  split at g <;> omega

theorem old_room (l : a≤x) (v : x<u+1)
    (g : Score.updated (D 0) c u k 0 a x=endRow D c u k a)
    (z : Open (u+(u-c)+1) (D.copy c u k j) (old c u a) (old c u x)) :
    B.oldTag c k x (endRow D c u k a-1)+ω ≤ B.oldTag c k x (endRow D c u k a) := by
  have e := old_full H l v g
  have q := B.room e (H.old_open z v)
  rw [new_height H (l.trans_lt v)]
  by_cases f : Score.branch (D 0) c k 0 a
  · have p := level H (l.trans_lt v) f
    have w := (H.sep.low.branch_iff l v (p.trans_eq e.score.symm)).mp f
    rw [if_pos f,Nat.add_sub_cancel,oldTag,oldTag,if_pos w,if_pos w,
      if_neg (show ¬ D 0 a a+1<D 0 c c by omega),if_neg (show D 0 a a+1≠D 0 c c by omega),
      Nat.add_sub_cancel,if_neg (not_lt.mpr p)]
    rcases p.lt_or_eq with r|r
    · rw [if_neg r.ne']
      exact q
    rw [←r,if_pos rfl]
    exact B.earlier_room H w v
  rw [if_neg f]
  rcases lt_or_ge (D 0 a a) (D 0 c c) with t|t
  · rw [B.fixed (show D 0 a a-1<D 0 c c by omega),B.fixed t]
    exact q
  have w := mt (H.sep.low.branch_iff l v (t.trans_eq e.score.symm)).mpr f
  rw [oldTag,oldTag,if_neg w,if_neg w]
  exact q

theorem open_room (e : Score.Full (D.copy c u k j 0) (u+(u-c)+1) a x)
    (z : Open (u+(u-c)+1) (D.copy c u k j) a x) :
    B.nextTag c k x (D.copy c u k j 0 a a-1)+ω ≤ B.nextTag c k x (D.copy c u k j 0 a a) := by
  have g := e.score
  have v := e.valid
  have l := e.le
  unfold Scores.copy at g ⊢
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at v
  rcases Neighbour.rect l H.lt H.un v with f|⟨b,d,rfl,rfl,w,p⟩|⟨b,rfl,w,p,q,_⟩
  · rw [Score.copy_internal f,Score.copy_internal (l.trans_lt f)] at g
    rw [Score.copy_internal (l.trans_lt f),nextTag,nextTag,if_pos f,if_pos f]
    exact B.room ⟨l,f.trans H.un,g⟩ (H.prefix_open z f)
  · rw [Score.copy_old H.lt w,Score.copy_old H.lt le_rfl] at g
    rw [Score.copy_old H.lt le_rfl,B.tag_old H,B.tag_old H]
    exact B.old_room H w p g z
  exact False.elim ((H.seam_covered w p q).elim (fun s => s e) (fun s => s z))

#print axioms open_room
end
end Account
end Fan
end GapStudy.GapNext.Leaf

