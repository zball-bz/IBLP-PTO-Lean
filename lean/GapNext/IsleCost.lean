import GapNext.IsleGuard

/-! The previous-distance clock pays for every live exposure. Strict decrease at the actual payer follows from loss of the endpoint of its proper interval. -/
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
variable (H : Step (δ+1) D u c k j) {G : Broad.Clock} (A : Covers δ G)
include H A

theorem prior (s : Second (u+1) D z) (g : Clear (δ+1) (u+1) D z) (a : z<c) :
    cost δ G (u+(u-c)+1) (D.copy c u k j) z ≤ cost δ G (u+1) D z := by
  have t := H.lt
  rw [fixed g,fixed (H.earlier s g (a.trans t))]
  unfold Broad.Clock.localTick
  have e : G.domain (width (u+1) D z) (slice D z) := A (g.smaller H.chart s.last)
  rcases Nat.eq_zero_or_pos (D 0 z u) with r|r
  · rw [H.outside_width a r]
    exact (G.transfer e (H.outside_cells a r)).2.le
  rw [H.local_width a r,inside_last (a.trans t).le r]
  rw [inside_last (a.trans t).le r] at e
  let i := c-(z+1)
  let v := u-(z+1)
  have p : z+1+i=c := by unfold i;omega
  have q : z+1+v=u := by unfold v;omega
  have h : Fire D (z+1+v) (z+1+i) k j := by rw [p,q];exact H.toFire
  have w := slice_fire h
  have l : u-z=v+1 := by omega
  have b : Bottom (slice D z) v k j := by
    intro a b
    rw [slice,q]
    exact H.bottom a b
  rw [l] at e
  rw [l,show u+(u-c)-z=v+(v-i)+1 by omega,←q,←p,slice_copy]
  exact (G.prepare e w b).2

theorem updated :
    Update (cost δ G) D u c k j := by
  constructor
  · intro z s l
    by_cases g : Clear (δ+1) (u+1) D z
    · rcases lt_or_ge z c with a|a
      · exact H.prior A s g a
      rw [fixed g,fixed (H.earlier s g l)]
      exact (G.restrict (A (g.smaller H.chart s.last)) (H.left_width s (Broad.plain s g.1) a l)
        (H.left_cells s (Broad.plain s g.1) a l)).2
    rw [full g]
    exact cost_cap A H.next (by omega)
  · intro z s
    by_cases g : Clear (δ+1) (u+1) D z
    · rcases lt_or_ge z c with a|a
      · rw [old_of_lt a]
        exact H.prior A s g a
      rw [fixed g,fixed (H.later g)]
      unfold Broad.Clock.localTick
      rw [H.right_width s a]
      exact (G.transfer (A (g.smaller H.chart s.last)) (H.right_cells s (Broad.plain s g.1) a)).2.le
    rw [full g]
    exact cost_cap A H.next (by have := s.last;unfold old;split <;> omega)
  intro s
  have g : Clear (δ+1) (u+1) D c := H.clear_payer s
  rw [fixed g,fixed (H.earlier s g H.lt)]
  have p := H.left_end s (Broad.plain s g.1) le_rfl H.lt
  have f : width (u+(u-c)+1) (D.copy c u k j) c<width (u+1) D c := by
    rw [inside_last H.lt.le H.live];omega
  have e : G.domain (width (u+1) D c) (slice D c) := A (g.smaller H.chart s.last)
  exact (G.transfer (G.trim e f.le) (H.left_cells s (Broad.plain s g.1) le_rfl H.lt)).2.trans_lt (G.drops e f)

#print axioms updated
end Step
end Isle
end Twin
end GapStudy.GapNext.Leaf
