import GapNext.IsleMoved

/-! An unmarked second child has no contacts across the join when it is copied to the left, and preserves its own subtable when moved to the right. -/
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

theorem no_copy (s : Second (u+1) D z) (g : Cheap (u+1) D z) (a : c≤z) (l : z<u)
    (e : u≤x) (v : x<u+(u-c)+1) : D.copy c u k j 0 z x=0 := by
  obtain ⟨y,rfl,b,t⟩ := H.old_of_large e v
  exact Nat.eq_zero_of_not_pos fun p => (H.cross s a l b t p).wide.not_ge (g l H.un (H.across l b t p) a)

theorem interior (s : Second (u+1) D z) (g₀ : Cheap (u+1) D z) (a : c≤z) (l : z<x)
    (v : x<u+1) (e : 0<D 0 z x) (p : x≤y) (r : i<2) :
    D.copy c u k j i (old c u x) (old c u y)=D i x y := by
  rw [Scores.copy,Score.copy_old H.lt p]
  rcases le_or_gt k i with q|q
  · exact Score.updated_above q
  obtain rfl : i=0 := by have := H.tier;omega
  rw [Score.updated,if_neg]
  intro t
  have := H.guard s a q
  have := g₀ l v e a
  have := t.1.2.2
  omega

theorem left_end (s : Second (u+1) D z) (g₀ : Cheap (u+1) D z) (a : c≤z) (l : z<u) :
    z+width (u+(u-c)+1) (D.copy c u k j) z<u := by
  have v : z<u+(u-c)+1 := by omega
  have g := H.core.width_pos v
  have p := width_bound v (D.copy c u k j)
  exact lt_of_not_ge fun e => g.ne' (H.no_copy s g₀ a l e (by omega))

theorem left_width (s : Second (u+1) D z) (g₀ : Cheap (u+1) D z) (a : c≤z) (l : z<u) :
    width (u+(u-c)+1) (D.copy c u k j) z≤width (u+1) D z := by
  have t := H.left_end s g₀ a l
  have g := H.core.width_pos (show z<u+(u-c)+1 by omega)
  rw [Scores.copy,Score.copy_internal t] at g
  have := width_ge (Nat.le_add_right _ _) (t.trans H.un) g
  omega

theorem left_cells (s : Second (u+1) D z) (g₀ : Cheap (u+1) D z) (a : c≤z) (l : z<u) :
    Agree (width (u+(u-c)+1) (D.copy c u k j) z) (slice D z) (slice (D.copy c u k j) z) := by
  intro i x y _ _ v
  have := H.left_end s g₀ a l
  rw [slice,slice,Scores.copy,Score.copy_internal (by omega)]

theorem right_width (s : Second (u+1) D z) (a : c≤z) :
    width (u+(u-c)+1) (D.copy c u k j) (old c u z)=width (u+1) D z := by
  have v := s.last
  have g := width_bound v D
  have r := H.d.width_pos v
  have cu := H.lt
  apply H.core.maximal (by rw [old_of_ge a];omega) (by rw [old_of_ge a];omega)
  · rw [show old c u z+width (u+1) D z=old c u (z+width (u+1) D z) by
      rw [old_of_ge a,old_of_ge (by omega)];omega,H.old_live (Nat.le_add_right _ _)]
    exact r
  intro x f w
  have t : u≤x := by rw [old_of_ge a] at f;omega
  obtain ⟨y,rfl,_,h⟩ := H.old_of_large t w
  have q : z+width (u+1) D z<y := by rw [old_of_ge a,old_of_ge (by omega)] at f;omega
  exact Nat.eq_zero_of_not_pos fun p => by
    have := width_ge (show z≤y by omega) h ((H.old_live (by omega)).mp p)
    omega

theorem right_cells (s : Second (u+1) D z) (g₀ : Cheap (u+1) D z) (a : c≤z) :
    Agree (width (u+1) D z) (slice D z) (slice (D.copy c u k j) (old c u z)) := by
  intro i x y r p v
  have w := width_bound s.last D
  have e (t : ℕ) : old c u z+1+t=old c u (z+1+t) := by
    rw [old_of_ge a,old_of_ge (by omega)]
    omega
  rw [slice,slice,e x,e y]
  exact (H.interior s g₀ a (by omega) (by omega) (H.d.descendant s.last (by omega) (by omega))
    (by omega) r).symm

#print axioms right_cells
end Step

end Isle
end Twin
end GapStudy.GapNext.Leaf
