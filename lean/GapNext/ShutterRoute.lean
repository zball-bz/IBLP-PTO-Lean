import GapNext.ShutterLid

/-! A hazard never arises across a seam. Both its endpoint and its second-row root lie together on the same side. -/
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

namespace Shutter
open Latch
namespace Action
variable (H : Action D u c k j)
include H

theorem keeps_z (e : Hazard (u+(u-c)+1) (D.copy c u k j) z (old c u x) p)
    (b : c≤x) (v : x<u+1) : ∃ w, z=old c u w ∧ Second (u+1) D w := by
  rcases H.second_source e.second with ⟨f,s⟩|r
  · rcases lt_or_ge z c with l|l
    · exact ⟨z,(old_of_lt l).symm,s⟩
    obtain ⟨rfl,rfl,d⟩ := H.token s l f b v e.live
    have g := e.wide
    rcases lt_or_ge p c with q|q
    · rw [← old_of_lt (u:=u) q,Scores.copy,Score.copy_old H.lt (q.le.trans b),
        Score.updated_above le_rfl] at g
      have t := e.live
      rw [Scores.copy,Score.copy_cross H.lt l f b,Score.seam,Score.updated_above le_rfl] at t
      exact (g.not_ge (Gate.barrier H.dry.gate H.d q b v d
        (t.trans_le (min_le_right ..)))).elim
    rw [Scores.copy,Score.copy_cross H.lt q (e.left.trans_lt f) b,Score.seam] at g
    exact (g.not_ge ((min_le_left ..).trans (min_le_left ..))).elim
  exact r

theorem keeps_p (e : Hazard (u+(u-c)+1) (D.copy c u k j) (old c u z) (old c u x) p)
    (s : Second (u+1) D z) (b : c≤x) (v : x<u+1) : ∃ a, p=old c u a := by
  rcases lt_or_ge p c with l|l
  · exact ⟨p,(old_of_lt l).symm⟩
  rcases lt_or_ge p u with f|f
  · have a : c≤z := by
      by_contra! d
      have q := e.left
      rw [old_of_lt d] at q
      omega
    have q := (monotone c u).lt_iff_lt.mp e.lt
    have w := e.wide
    rw [Scores.copy,Score.copy_cross H.lt l f b,Score.seam] at w
    have d := H.source s a (w.trans_le (min_le_right ..))
    obtain ⟨h,g,r,t⟩ := H.dry.dry ⟨s,q,v,(H.old_live q.le).mp e.live,a,d⟩
    obtain rfl : k=0 := Nat.eq_zero_of_not_pos fun z =>
      (H.higher z).hit.ne' (t.roof (r.trans (Nat.le_of_lt_succ v)) H.un)
    have := H.fee.trans (H.d.low.bound H.lt H.un)
    have a' : 1<j := w.trans_le ((min_le_left ..).trans (min_le_left ..))
    omega
  obtain ⟨a,m,_⟩ := H.old_of_large f (e.left.trans_lt (e.lt.trans e.last))
  exact ⟨a,m⟩

theorem source_block (e : Hazard (u+(u-c)+1) (D.copy c u k j) z x p) :
    (x<u ∧ Hazard (u+1) D z x p) ∨
    ∃ w y a, z=old c u w ∧ x=old c u y ∧ p=old c u a ∧ Hazard (u+1) D w y a := by
  rcases lt_or_ge x u with v|v
  · have s : Second (u+1) D z := by
      rcases H.second_source e.second with ⟨_,s⟩|⟨w,rfl,s⟩
      · exact s
      have l := e.lt
      have a : w<c := by by_contra! h;rw [old_of_ge h] at l;omega
      rwa [old_of_lt a]
    have q := e.live
    have l := e.wide
    rw [Scores.copy,Score.copy_internal v] at q l
    exact .inl ⟨v,s,e.lt,v.trans H.un,q,e.left,l⟩
  obtain ⟨y,rfl,b,l⟩ := H.old_of_large v e.last
  obtain ⟨w,rfl,s⟩ := H.keeps_z e b l
  obtain ⟨a,rfl⟩ := H.keeps_p e s b l
  have w₁ := (monotone c u).lt_iff_lt.mp e.lt
  have a₁ := (monotone c u).le_iff_le.mp e.left
  have q := e.wide
  rw [Scores.copy,Score.copy_old H.lt (a₁.trans w₁.le)] at q
  exact .inr ⟨_,_,_,rfl,rfl,rfl,s,w₁,l,(H.old_live w₁.le).mp e.live,a₁,H.source s a₁ q⟩

theorem next : Dry (u+(u-c)+1) (D.copy c u k j) := by
  refine ⟨H.core,H.gate,?_⟩
  intro z x p e
  rcases H.source_block e with ⟨h,m⟩|⟨w,y,a,rfl,rfl,rfl,m⟩
  · obtain ⟨v,b,l,t⟩ := H.dry.dry m
    rw [Scores.copy,Score.copy_internal (m.left.trans_lt (m.lt.trans h))]
    exact ⟨v,b,l,H.kept t (l.trans_lt h)⟩
  obtain ⟨_,b,l,t⟩ := H.dry.dry m
  exact ⟨H.frozen m,H.moved t m l⟩

#print axioms next
end Action
end Shutter
end Twin
end GapStudy.GapNext.Leaf
