import GapNext.FanEdges

/-! Each terminal preparation preserves the bound. Only the final cut spends it. -/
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
noncomputable section
variable {γ : Point (s+1)}
namespace Plan
variable (A : Plan (u+1) D β τ) (H : Charge D u c k j) (f : A.Return c u k j)

include H
theorem new_low (f : A.Return c u k j) (l : x < y) (q : y < u+(u-c)+1)
    (t : 0 < i) (r : i ≤ D.copy c u k j 0 x y) :
    Edge (price β ((A.b.update H).tag x i)) (A.move f x) (A.move f y) := by
  change Edge (price β (A.b.nextTag c k x i)) _ _
  unfold Scores.copy at r
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at q
  rcases Neighbour.rect l.le H.lt H.un q with e|⟨v,w,rfl,rfl,b,z⟩|⟨w,rfl,b,m,d,a⟩
  · rw [Score.copy_internal e] at r
    rw [Account.nextTag,if_pos (l.trans e),move,move,if_pos (l.trans e),if_pos e]
    exact A.inner_low H f l e t r
  · rw [Score.copy_old H.lt b] at r
    rw [A.move_old H,A.move_old H,A.b.tag_old H]
    exact A.old_low H ((monotone c u).lt_iff_lt.mp l) z t r
  rw [Score.copy_cross H.lt b m d] at r
  rw [A.move_old H,move,if_pos m,Account.nextTag,if_pos m]
  exact A.seam_low H f b m d a t r

theorem new_inc (f : A.Return c u k j) (l : x < y) (q : y < u+(u-c)+1) :
    A.move f x < A.move f y := by
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at q
  rcases Neighbour.rect l.le H.lt H.un q with e|⟨v,w,rfl,rfl,b,z⟩|⟨w,rfl,b,m,d,a⟩
  · rw [move,move,if_pos (l.trans e),if_pos e]
    exact f.inc (A.in_scope (l.trans e)) (A.in_scope e) (A.inc l (e.trans H.un))
  · rw [A.move_old H,A.move_old H]
    exact A.inc ((monotone c u).lt_iff_lt.mp l) z
  rw [A.move_old H,move,if_pos m]
  rcases d.lt_or_eq with d|rfl
  · exact (f.below (A.in_scope m)).trans (A.inc d a)
  exact f.below (A.in_scope m)

def update (f : A.Return c u k j) : Plan (u+(u-c)+1) (D.copy c u k j) β τ where
  b := A.b.update H
  role := A.move f
  above := by
    intro i l
    rcases Account.cases H l with e|⟨x,rfl,v⟩
    · rw [move,if_pos e]
      have z := f.inc A.hub (A.in_scope e) (A.above (e.trans H.un))
      rwa [A.fix_fee H f (Finset.mem_insert_self _ _)] at z
    rw [A.move_old H]
    exact A.above v
  below := by
    intro i l
    rcases Account.cases H l with e|⟨x,rfl,v⟩
    · rw [move,if_pos e]
      exact (f.below (A.in_scope e)).trans (A.below (H.lt.trans H.un))
    rw [A.move_old H]
    exact A.below v
  inc := A.new_inc H f
  low := A.new_low H f
  high := A.new_high H f


omit H
theorem ready (w : Events k j u D m E) (p : Nonempty (Plan (u+1) D β τ)) :
    Nonempty (Plan (m+1) E β τ) := by
  induction w with
  | stop => exact p
  | step _ v ih =>
    obtain ⟨B⟩ := ih
    let r : Charge _ _ _ _ _ := ⟨v,B.b.d⟩
    obtain ⟨g⟩ := B.reflect r
    exact ⟨B.update r g⟩

#print axioms ready
end Plan
end
end Fan
end GapStudy.GapNext.Leaf

