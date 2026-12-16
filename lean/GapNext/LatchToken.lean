import GapNext.LatchUniform

/-! At a blocked endpoint reserve the entire inner interval. Clear subproblems use their actual minimum rank, strictly smaller than that interval. -/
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

namespace Latch

noncomputable section
open Classical
def cost (β : Point (s+1)) (n : ℕ) (D : Scores) (z : ℕ) : O :=
  if Clear n D z then minimum (width n D z) (slice D z) else depth β

theorem fixed (g : Clear n D z) (A : Center β) :
    cost β n D z = (allWidths A).localTick n D z := by
  unfold cost
  rw [if_pos (c:=Clear n D z) g]
  rfl

theorem full (g : ¬Clear n D z) : cost β n D z=depth β := by rw [cost,if_neg g]

theorem cost_cap (A : Center β) (d : Core n D) (v : z<n) : cost β n D z ≤ depth β := by
  by_cases g : Clear n D z
  · rw [fixed g A]
    exact ((allWidths A).bounded (g.shape d v)).le
  rw [cost,if_neg g]

theorem cut_cost (A : Center β) (d : Core n D) (l : m≤n) (v : z<m) :
    cost β m D z ≤ cost β n D z := by
  by_cases g : Clear n D z
  · rw [fixed g A,fixed (Clear.trim g l) A]
    exact (allWidths A).cut (g.shape d (v.trans_le l)) (d.trim_width v l)
  rw [full g]
  exact cost_cap A (d.trim l) v

theorem read_cost (A : Center β) (d : Core n D) (l : Agree n D E) (v : z<n) :
    cost β n E z ≤ cost β n D z := by
  by_cases g : Clear n D z
  · rw [fixed g A,fixed (Clear.read g l) A]
    have q := le_antisymm (l.width_le d v) (Agree.width_le l.symm (l.core d) v)
    unfold Gauge.localTick
    rw [←q]
    exact ((allWidths A).transfer (g.shape d v) (l.slice (width_bound v D))).2.le
  rw [full g]
  exact cost_cap A (l.core d) v

namespace Step
variable (H : Step D u c k j) (A : Center β)
include H A

theorem prior (s : Second (u+1) D z) (g : Clear (u+1) D z) (a : z<c) :
    cost β (u+(u-c)+1) (D.copy c u k j) z ≤ cost β (u+1) D z := by
  have t := H.lt
  rw [fixed g A,fixed (H.earlier_clear s g (a.trans t)) A]
  unfold Gauge.localTick
  let G := allWidths A
  have e : G.domain (width (u+1) D z) (slice D z) := g.shape H.d s.last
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
  rw [l] at e
  rw [l,show u+(u-c)-z=v+(v-i)+1 by omega,←q,←p,slice_copy]
  exact (G.prepare e w).2

theorem updated :
    Update (cost β) D u c k j := by
  constructor
  · intro z s l
    by_cases g : Clear (u+1) D z
    · rcases lt_or_ge z c with a|a
      · exact H.prior A s g a
      rw [fixed g A,fixed (H.earlier_clear s g l) A]
      exact ((allWidths A).restrict (g.shape H.d s.last) (H.left_width s (Clear.cheap g s) a l)
        (H.left_cells s (Clear.cheap g s) a l)).2
    rw [full g]
    exact cost_cap A H.core (by omega)
  · intro z s
    by_cases g : Clear (u+1) D z
    · rcases lt_or_ge z c with a|a
      · rw [old_of_lt a]
        exact H.prior A s g a
      rw [fixed g A,fixed (H.old_clear g) A]
      unfold Gauge.localTick
      rw [H.right_width s a]
      exact ((allWidths A).transfer (g.shape H.d s.last) (H.right_cells s (Clear.cheap g s) a)).2.le
    rw [full g]
    exact cost_cap A H.core (by have := s.last;unfold old;split <;> omega)
  intro s
  have g : Clear (u+1) D c := H.clear_payer s
  rw [fixed g A,fixed (H.earlier_clear s g H.lt) A]
  have p := H.left_end s (Clear.cheap g s) le_rfl H.lt
  have f : width (u+(u-c)+1) (D.copy c u k j) c<width (u+1) D c := by
    rw [inside_last H.lt.le H.live];omega
  let G := allWidths A
  have e : G.domain (width (u+1) D c) (slice D c) := g.shape H.d s.last
  exact (G.transfer (G.trim e f.le) (H.left_cells s (Clear.cheap g s) le_rfl H.lt)).2.trans_lt (G.drops e f)

#print axioms updated
end Step
end
end Latch
end Twin
end GapStudy.GapNext.Leaf
