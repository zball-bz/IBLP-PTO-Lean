import GapNext.TwinIntervals

/-! If a terminal payment lies strictly inside the low interval, renumbering the interval commutes with the actual score update. -/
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

theorem slice_fire (f : Fire D (z+1+u) (z+1+c) k j) :
    Fire (slice D z) u c k j :=
  ⟨by have := f.lt;omega,f.tier,f.fee⟩

theorem slice_copy (D : Scores) (z c u k j : ℕ) :
    slice (D.copy (z+1+c) (z+1+u) k j) z=(slice D z).copy c u k j := by
  have e (a : ℕ) : u≤a → z+1+a-(u-c)=z+1+(a-(u-c)) := by intros;omega
  funext i x y
  simp only [Scores.copy,Score.copy,Score.seam,Score.cap,Score.updated,Score.branch,slice,
    Nat.add_lt_add_iff_left,Nat.add_le_add_iff_left,Nat.add_sub_add_left]
  by_cases r : y<u
  · rw [if_pos r,if_pos r]
  rw [if_neg r,if_neg r,e _ (not_lt.mp r)]
  by_cases f : x<u
  · simp only [f,if_true]
    congr 3
  simp only [f,if_false,e _ (not_lt.mp f),Nat.add_le_add_iff_left]
  congr 2

namespace Move
variable (H : Move D u c k j)
include H

theorem outside_width (a : z<c) (l : D 0 z u=0) :
    width (u+(u-c)+1) (D.copy c u k j) z=width (u+1) D z := by
  have e := a.trans H.lt
  have v := e.trans H.un
  have w := width_bound v D
  have g : z+width (u+1) D z<u := by
    by_contra! h
    have := H.d.width_pos v
    rwa [show z+width (u+1) D z=u by omega,l,lt_self_iff_false] at this
  apply H.core.maximal (by omega) (by omega)
  · rw [Scores.copy,Score.copy_internal g]
    exact H.d.width_pos v
  intro x f q
  apply Nat.eq_zero_of_not_pos
  intro p
  rcases lt_or_ge x u with r|r
  · rw [Scores.copy,Score.copy_internal r] at p
    exact f.not_ge (width_ge (by omega) (r.trans H.un) p)
  obtain ⟨_,rfl,b,h⟩ := H.old_of_large r q
  exact (H.across e b h p).ne' l

theorem outside_cells (a : z<c) (l : D 0 z u=0) :
    Agree (width (u+1) D z) (slice D z) (slice (D.copy c u k j) z) := by
  intro i x y _ p q
  have v := (a.trans H.lt).trans H.un
  have w := width_bound v D
  have g := H.d.width_pos v
  have h : z+width (u+1) D z<u := by
    by_contra! e
    exact g.ne' (by rw [show z+width (u+1) D z=u by omega];exact l)
  rw [slice,slice,Scores.copy,Score.copy_internal (by omega)]

theorem local_width (a : z<c) (l : 0<D 0 z u) :
    width (u+(u-c)+1) (D.copy c u k j) z=u+(u-c)-z := by
  have v := a.trans H.lt
  apply inside_last (by omega)
  have e := (H.old_live v.le).mpr l
  rwa [old_of_lt a,old_of_ge H.lt.le] at e

#print axioms local_width
end Move
end Twin
end GapStudy.GapNext.Leaf
