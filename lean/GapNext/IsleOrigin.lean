import GapNext.IslePivot

/-! No new exception spans a seam. Its root and the endpoint move together. -/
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

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}
namespace Step
variable {tight : Bool} (H : Step δ D u c k j tight)
include H

theorem prefix_second (e : Second (u+(u-c)+1) (D.copy c u k j) z) (l : z<u) :
    Second (u+1) D z := by
  obtain ⟨a,t,w⟩ := e
  exact ⟨a,t,H.prefix_pair w l⟩

theorem right_second (e : Second (u+(u-c)+1) (D.copy c u k j) (old c u z)) :
    Second (u+1) D z := by
  rcases H.second_source e with ⟨l,s⟩|⟨w,q,s⟩
  · have a : z<c := by by_contra h;rw [old_of_ge (not_lt.mp h)] at l;omega
    rwa [old_of_lt a] at s
  exact (monotone c u).injective q ▸ s

theorem prefix_hot (e : Hazard (u+(u-c)+1) (D.copy c u k j) z x p) (l : x<u) :
    Hazard (u+1) D z x p := by
  have v := e.live
  have w := e.wide
  rw [Scores.copy,Score.copy_internal l] at v w
  exact ⟨H.prefix_second e.second (e.lt.trans l),e.lt,l.trans H.un,v,e.left,w⟩

theorem left_out (e : Hazard (u+(u-c)+1) (D.copy c u k j) z (old c u x) p)
    (b : c≤x) (v : x<u+1) (a : c≤z) (f : z<u) : False := by
  have g := H.cross (H.prefix_second e.second f) a f b v e.live
  have w := e.wide
  rcases lt_or_ge p c with l|l
  · rw [←old_of_lt (u:=u) l,Scores.copy,Score.copy_old H.lt (l.le.trans b),
      Score.updated_frozen l] at w
    exact w.not_ge (H.chart.outside g l b (Nat.le_of_lt_succ v))
  obtain ⟨rfl,q⟩ := H.lower_cap g
  rw [Scores.copy,Score.copy_cross H.lt l (e.left.trans_lt f) b,Score.seam] at w
  exact w.not_ge ((min_le_left _ _).trans ((min_le_left _ _).trans q))

theorem old_hub (e : Hazard (u+(u-c)+1) (D.copy c u k j)
    (old c u z) (old c u x) p) (b : c≤x) (v : x<u+1) :
    ∃ r, p=old c u r := by
  rcases lt_or_ge p c with f|f
  · exact ⟨_,(old_of_lt f).symm⟩
  rcases lt_or_ge p u with q|q
  · have t := e.left
    have a : c≤z := by by_contra n;rw [old_of_lt (not_le.mp n)] at t;omega
    have w := e.wide
    rw [Scores.copy,Score.copy_cross H.lt f q b,Score.seam] at w
    have m := (monotone c u).lt_iff_lt.mp e.lt
    have g := H.right_second e.second
    have d : Hazard (u+1) D z x c :=
      ⟨g,m,v,(H.old_live m.le).mp e.live,a,H.wide_original g a (w.trans_le (min_le_right _ _))⟩
    obtain ⟨rfl,j⟩ := H.lower_cap d
    exact False.elim (w.not_ge ((min_le_left _ _).trans ((min_le_left _ _).trans j)))
  obtain ⟨r,w,_⟩ := H.old_of_large q (e.left.trans_lt (e.lt.trans e.last))
  exact ⟨r,w⟩

theorem original (e : Hazard (u+(u-c)+1) (D.copy c u k j) z x p) :
    (x<u ∧ Hazard (u+1) D z x p) ∨
    ∃ i y a, z=old c u i ∧ x=old c u y ∧ p=old c u a ∧ Hazard (u+1) D i y a := by
  rcases lt_or_ge x u with l|l
  · exact .inl ⟨l,H.prefix_hot e l⟩
  obtain ⟨y,rfl,b,v⟩ := H.old_of_large l e.last
  have g : ∃ i, z=old c u i := by
    rcases lt_or_ge z c with q|q
    · exact ⟨_,(old_of_lt q).symm⟩
    rcases lt_or_ge z u with f|f
    · exact (H.left_out e b v q f).elim
    obtain ⟨i,h,_⟩ := H.old_of_large f (e.lt.trans e.last)
    exact ⟨i,h⟩
  obtain ⟨i,rfl⟩ := g
  obtain ⟨a,rfl⟩ := H.old_hub e b v
  have h := H.right_second e.second
  have w := e.wide
  have m := (monotone c u).lt_iff_lt.mp e.lt
  have q := (monotone c u).le_iff_le.mp e.left
  rw [Scores.copy,Score.copy_old H.lt (q.trans m.le)] at w
  exact .inr ⟨_,_,_,rfl,rfl,rfl,h,m,v,(H.old_live m.le).mp e.live,q,H.wide_original h q w⟩

#print axioms original
end Step

end Isle
end Twin
end GapStudy.GapNext.Leaf
