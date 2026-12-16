import GapNext.BroadClock

/-! Here a four-column exception may occur inside an earlier child's low interval. Every subinterval again satisfies the weakened conditions. -/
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

namespace Broad
open Latch

abbrev Soft (n : ℕ) (D : Scores) := Chart n D false

theorem subchart (g : Soft n D) (w : View n D h m E) : Soft m E := by
  refine ⟨w.core g.d,?_⟩
  intro z x p e
  have f : Hazard n D (h+z) (h+x) (h+p) :=
    ⟨w.second e.second,Nat.add_lt_add_left e.lt _,w.at_col e.last,w.low e.lt.le e.last e.live,
      Nat.add_le_add_left e.left _,
      e.wide.trans_eq (w.cell (by decide) (e.left.trans e.lt.le) e.last).symm⟩
  have q := g.rule f
  have := q.pos
  have := q.endAt
  refine ⟨by omega,by omega,?_,?_,?_,?_,fun h => by contradiction⟩
  · rw [←w.cell (by decide) le_rfl e.last,q.hi]
  · intro y a b
    rw [←w.cell (by decide) a (b.trans_lt e.last)]
    exact q.span (Nat.add_le_add_left a _) (Nat.add_le_add_left b _)
  · intro y a b
    rw [←w.cell (by decide) ((e.left.trans e.lt.le).trans a) b]
    exact q.roof (Nat.add_le_add_left a _) (w.at_col b)
  intro i y a b c d
  rw [←w.cell (by decide) (b.trans c.le) d]
  exact q.sink (Nat.add_lt_add_left a _) (Nat.add_le_add_left b _) (Nat.add_lt_add_left c _)
    (w.at_col d)

theorem sub (g : Soft n D) (v : z<n) : Soft (width n D z) (slice D z) :=
  subchart g (h:=z+1) ⟨width_bound v D,fun _ _ _ => rfl⟩

theorem small (g : Soft n D) (l : n≤4) : Chart n D := by
  refine ⟨g.d,?_⟩
  intro z x p e
  have f := g.rule e
  refine ⟨f.pos,f.endAt,f.hi,f.span,f.roof,f.sink,?_⟩
  intro _ w _ _ _ y r v
  have := f.endAt
  omega

def Short (M : Clock) := ∀ {n D}, n≤4 → Soft n D → M.domain n D

theorem start : ∃ M : Clock, M.limit<depth second ∧ Short M := by
  have A : Center first := center 1 (by decide) (by decide)
  have B : Center second := center 2 (by decide) (by decide)
  have a : (account A).limit<depth second :=
    B.successor (Dynamic.depth_lt (Dynamic.initial_lt _ _ (by decide) _))
  obtain ⟨M,m,p⟩ := compile B (account A) (fun _ _ e => e) a
  exact ⟨M,m,fun l h => p (small h l)⟩

#print axioms start
end Broad
end Twin
end GapStudy.GapNext.Leaf
