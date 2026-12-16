import GapNext.TwinGauge

/-! When the payer is to the left of a second child, the original descendant interval moves intact. The interval in the left copy is a prefix, strict if the child itself can pay. -/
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

namespace Charge
variable (H : Charge D u c k j)
include H

theorem left_end (s : Second (u+1) D z) (a : c≤z) (l : z<u) :
    z+width (u+(u-c)+1) (D.copy c u k j) z<u := by
  have v : z<u+(u-c)+1 := by omega
  have g := H.next.width_pos v
  have p := width_bound v (D.copy c u k j)
  exact lt_of_not_ge fun e => g.ne' (H.no_cross s a l e (by omega))

theorem left_width (s : Second (u+1) D z) (a : c≤z) (l : z<u) :
    width (u+(u-c)+1) (D.copy c u k j) z≤width (u+1) D z := by
  have t := H.left_end s a l
  have g := H.next.width_pos (show z<u+(u-c)+1 by omega)
  rw [Scores.copy,Score.copy_internal t] at g
  have := width_ge (Nat.le_add_right _ _) (t.trans H.un) g
  omega

theorem left_cells (s : Second (u+1) D z) (a : c≤z) (l : z<u) :
    Agree (width (u+(u-c)+1) (D.copy c u k j) z) (slice D z) (slice (D.copy c u k j) z) := by
  intro i x y _ _ v
  have := H.left_end s a l
  rw [slice,slice,Scores.copy,Score.copy_internal (by omega)]

theorem right_width (s : Second (u+1) D z) (a : c≤z) :
    width (u+(u-c)+1) (D.copy c u k j) (old c u z)=width (u+1) D z := by
  have v := s.last
  have g := width_bound v D
  have r := H.d.width_pos v
  have cu := H.lt
  apply H.next.maximal (by rw [old_of_ge a];omega) (by rw [old_of_ge a];omega)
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

theorem right_cells (s : Second (u+1) D z) (a : c≤z) :
    Agree (width (u+1) D z) (slice D z) (slice (D.copy c u k j) (old c u z)) := by
  intro i x y r p v
  have w := width_bound s.last D
  have e (t : ℕ) : old c u z+1+t=old c u (z+1+t) := by
    rw [old_of_ge a,old_of_ge (by omega)]
    omega
  rw [slice,slice,e x,e y]
  exact (H.interior s a (by omega) (by omega) (H.d.descendant s.last (by omega) (by omega))
    (by omega) r).symm

#print axioms right_cells
end Charge
end Twin
end GapStudy.GapNext.Leaf
