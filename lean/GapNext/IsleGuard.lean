import GapNext.IsleClear

/-! Reserve the entire cost of the previous distance level for a blocked child. A child with an active body uses the smaller clock itself. -/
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

def Covers (δ : ℕ) (M : Broad.Clock) := ∀ {n D}, Soft δ n D → M.domain n D

noncomputable section
open Classical
def cost (δ : ℕ) (M : Broad.Clock) (n : ℕ) (D : Scores) (z : ℕ) : O :=
  if Clear (δ+1) n D z then M.localTick n D z else M.limit

variable {M : Broad.Clock}

theorem fixed (g : Clear (δ+1) n D z) :
    cost δ M n D z = M.localTick n D z := if_pos g

theorem full (g : ¬Clear (δ+1) n D z) : cost δ M n D z=M.limit := if_neg g

theorem cost_cap (A : Covers δ M) (d : Chart (δ+1) n D) (v : z<n) : cost δ M n D z≤M.limit := by
  by_cases g : Clear (δ+1) n D z
  · rw [fixed g]
    exact (M.bounded (A (g.smaller d v))).le
  rw [full g]

theorem cut_cost (A : Covers δ M) (d : Chart (δ+1) n D) (l : m≤n) (v : z<m) :
    cost δ M m D z ≤ cost δ M n D z := by
  by_cases g : Clear (δ+1) n D z
  · rw [fixed g,fixed (Clear.trim g l)]
    exact (M.restrict (A (g.smaller d (v.trans_le l))) (d.d.trim_width v l)
      (Agree.refl _ _)).2
  rw [full g]
  exact cost_cap A (d.trim l) v

theorem read_cost (A : Covers δ M) (d : Chart (δ+1) n D) (l : Agree n D E) (v : z<n) :
    cost δ M n E z ≤ cost δ M n D z := by
  by_cases g : Clear (δ+1) n D z
  · rw [fixed g,fixed (Clear.read g l)]
    have q := le_antisymm (l.width_le d.d v) (Agree.width_le l.symm (l.core d.d) v)
    unfold Broad.Clock.localTick
    rw [←q]
    exact (M.transfer (A (g.smaller d v)) (l.slice (width_bound v D))).2.le
  rw [full g]
  exact cost_cap A (d.read l) v

#print axioms read_cost
end
end Isle
end Twin
end GapStudy.GapNext.Leaf
