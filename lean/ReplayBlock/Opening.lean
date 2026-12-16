import ReplayBlock.Trigger

/-! The restriction of the simultaneous copy to all stamps strictly
before the cut is the original action of the caller. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock Refutation Refutation.Lineage
variable {m n v i j : ℕ} {B E : Book} {D : Layout m} {p q w : Position m} {x y z : Mark m}

def Layout.behind (D : Layout m) (z : Mark m) :=
  if z.level<D.base then z else key m D.caller D.land (D.reindex z.column)

namespace Mounted
variable (h : Mounted D B v)
include h

theorem front : Front D.caller (D.dest B) D.land (wall m D.atCol+D.grade) := by
  refine h.seam.front.trans (h.origin.low ?_)
  have a := D.top_fit h.wide
  rw [D.start_stop] at a
  exact (by unfold top cell Layout.atCol;have := D.small;omega :
    wall m D.atCol+D.grade≤top m (D.reindex D.col)).trans a

theorem landing (a : Seen B v D.src) :
    Continues D.grade D.tgt (D.image D.src) := by
  rw [h.chart.toRouting.image a,show D.src.level=D.base from rfl,show D.src.column=D.col from rfl,D.now,D.cols_base]
  exact Continues.front h.front

theorem named (a : Seen B v D.src) (e : Earlier z D.src) :
    D.image z=D.behind z := by
  rcases prev_or.mp e with t|t
  · have l : z.level<D.base := t.1
    rw [Layout.behind,if_pos l,Layout.image,if_pos l]
  have q : z.level=D.base := t.1
  have r : z.column<D.col := t.2.2.1
  rw [Layout.behind,if_neg (not_lt_of_ge q.ge),h.chart.toRouting.image (a.prev e),q,D.now,D.cols_base]
  exact (h.front.low (show top m (D.reindex z.column)≤wall m D.atCol+D.grade from
    (slot_lt (D.reindex.lt r) (Nat.le_succ _)).le.trans (Nat.le_add_right _ _))).stamp.symm
end Mounted

theorem Trigger.back {s : ℕ} (t : Trigger w D) (h : Host w D.src p)
    (f : Move x y) (a : x=D.src) (b : y=D.tgt) (c : s=D.grade)
    (l : ∀ ⦃z⦄ (e : Earlier z x), Connection (f.sub e))
    (z : ∀ z, Earlier z x → f.act z = D.behind z) :
    (Position.geo m).Back s p w f := by
  subst x y s
  have d := t.mounted h
  have seen := p.seen.prior h.uses
  have eq (u) (e : Earlier u D.src) : D.image u=f.act u :=
    (d.named seen e).trans (z u e).symm
  have b : Package w D.src D.image D.block := by
    refine ⟨t.block,t.go,t.before,?_,fun _ a => ⟨_,t.clone a⟩⟩
    intro y e
    rw [eq _ e]
    exact ⟨f.sub e,l e,fun _ p => (eq _ (p.trans e)).symm⟩
  exact b.restore h _ (d.landing seen) eq

#print axioms Trigger.back
end GapStudy.Station
