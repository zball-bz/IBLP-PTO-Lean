import GapNext.IsleIntervals

/-! Every short subdiagram is tight because the longest exceptional segment, when present, ends at the last column. -/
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

theorem Chart.relax (g : Chart δ n D) : Chart δ n D false := by
  refine ⟨g.d,?_⟩
  intro z x p h
  have t := g.rule h
  exact ⟨t.pos,t.endAt,t.hi,t.span,t.roof,t.sink,fun q => (Bool.false_ne_true q.1).elim⟩

abbrev Soft (δ n : ℕ) (D : Scores) := Chart δ n D false

theorem subchart (g : Soft δ n D) (w : View n D h m E) : Soft δ m E := by
  refine ⟨w.core g.d,?_⟩
  intro z x p e
  have f : Hazard n D (h+z) (h+x) (h+p) :=
    ⟨w.second e.second,Nat.add_lt_add_left e.lt _,w.at_col e.last,w.low e.lt.le e.last e.live,
      Nat.add_le_add_left e.left _,
      e.wide.trans_eq (w.cell (by decide) (e.left.trans e.lt.le) e.last).symm⟩
  have q := g.rule f
  have := q.pos
  have := q.endAt
  refine ⟨by omega,by omega,?_,?_,?_,?_,fun q => (Bool.false_ne_true q.1).elim⟩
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

theorem sub (g : Soft δ n D) (v : z<n) : Soft δ (width n D z) (slice D z) :=
  subchart g (h:=z+1) ⟨width_bound v D,fun _ _ _ => rfl⟩

theorem small (g : Soft δ n D) (l : n≤δ+1) : Chart δ n D := by
  refine ⟨g.d,?_⟩
  intro z x p e
  have f := g.rule e
  refine ⟨f.pos,f.endAt,f.hi,f.span,f.roof,f.sink,?_⟩
  intro e w _ _ _ y r v
  have := e.2
  omega


theorem reduce (g : Soft (δ+1) n D)
    (t : ∀ {z x p}, Hazard n D z x p → x≠p+(δ+1)) : Soft δ n D := by
  refine ⟨g.d,?_⟩
  intro z x p e
  have f := g.rule e
  have := f.endAt
  have := t e
  exact ⟨f.pos,by omega,f.hi,f.span,f.roof,f.sink,fun q => (Bool.false_ne_true q.1).elim⟩

#print axioms small
end Isle
end Twin
end GapStudy.GapNext.Leaf
