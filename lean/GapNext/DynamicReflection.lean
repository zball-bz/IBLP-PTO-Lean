import GapNext.DynamicWell
import TBMS.PTO

/-! Simultaneous preservation of all true strict-root facts in a chosen finite
diagram, and of every genuinely cheaper endpoint assertion. The proof reads a single
scheduled copy. It never requires an edge rooted at its own source.
The argument follows OneY/PairPTO/ThresholdStage and its upstream dependencies in
Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0, see ../LICENSE-WO-PTO-Lean),
with the strict initial charge convention used throughout this development. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


noncomputable instance ordered (r : ℕ) : LinearOrder (Point (r+1)) :=
  @IsWellOrder.linearOrder _ _ (order (Nat.succ_pos r))

instance wf (r : ℕ) : WellFoundedLT (Point (r+1)) := ⟨(order (Nat.succ_pos r)).wf⟩

abbrev Edge {r : ℕ} (p x y : Point r) := rel 0 p x y

variable {p x y z : Point (r+1)}

theorem weaken {s : Point (r+1)} (h : s < p) (e : Edge p x y) : Edge s x y :=
  rel_weaken h e

theorem chain (h : Edge p x y) (g : Edge p y z) : Edge p x z := by
  obtain ⟨s,a⟩ := h
  obtain ⟨t,b⟩ := g
  obtain ⟨l,u,hxy,m⟩ := (edge_iff (Nat.le_max_left s t)
    a.2.1 a.2.2.1.1 a.2.2.1.2.1).mpr a
  obtain ⟨_,_,hyz,v⟩ := (edge_iff (Nat.le_max_right s t)
    b.2.1 b.2.2.1.1 b.2.2.1.2.1).mpr b
  let D := stage (r+1) (max s t)
  have e := (D.valid.layer l).same hxy.2.2 hyz.2.2 (D.slot hyz.2.1)
  exact ⟨max s t,l,u,⟨hxy.1,hyz.2.1,hxy.2.2.trans hyz.2.2⟩,
    le_trans ((le_min m v).trans_eq e) (min_le_left _ _)⟩

theorem complete (f : Fin n → Point (r+1)) (c : Fin n)
    (inc : StrictMono f) (b : ∀ i, f i < y) (a : Edge p (f c) y) :
    ∃ g : Fin n → Point (r+1), StrictMono g ∧ (∀ i, g i < f c) ∧
      (∀ i, i < c → g i=f i) ∧
      (∀ j k l, Edge (f j) (f k) (f l) → Edge (g j) (g k) (g l)) ∧
      (∀ j k, f j < p → Edge (f j) (f k) y → Edge (g j) (g k) (f c)) := by
  choose v hv using fun i => (f i).born
  obtain ⟨j,u⟩ := y.born
  obtain ⟨k,w⟩ := p.born
  let Q : Request := ⟨0,p.name,(f c).name,y.name⟩
  obtain ⟨t,e,d⟩ := fair Q (max (max j k) (Finset.univ.sup v))
  have ft (i) : (f i).Alive t := Point.Alive.mono (hv i)
    ((Finset.le_sup (f:=v) (Finset.mem_univ i)).trans ((le_max_right ..).trans e))
  have yt : y.Alive t := Point.Alive.mono u ((le_max_left ..).trans ((le_max_left ..).trans e))
  have pt : p.Alive t := Point.Alive.mono w ((le_max_right ..).trans ((le_max_left ..).trans e))
  let S := stage (r+1) t
  have ct : S.Edge Q.k Q.p Q.c Q.u := rel_at pt (ft c) yt a
  have sw : stage (r+1) (t+1) = S.fire Q ct := stage_fire d ct
  have lo (i) : S.Before (f i).name Q.u := lt_at (ft i) yt (b _)
  let g : Fin n → Point (r+1) := fun i => ⟨S.read Q (f i).name,t+1,by
    rw [sw];exact S.read_lt Q ct (lo i)⟩
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro i j l
    exact ⟨t+1,sw.symm ▸ S.read_before Q ct (lo i) (lo j) (lt_at (ft i) (ft j) (inc l))⟩
  · exact fun i => ⟨t+1,sw.symm ▸ S.read_below Q ct (lo i)⟩
  · intro i l
    have v : S.pos (f i).name < S.pos Q.c := (lt_at (ft i) (ft c) (inc l)).2.2
    exact Point.ext (show S.read Q (f i).name = (f i).name from if_pos v)
  · exact fun i j k h => ⟨t+1,sw.symm ▸ S.read_edge Q ct (lo i) (lo j) (lo k)
      (rel_at (ft i) (ft j) (ft k) h)⟩
  exact fun i j l h => ⟨t+1,sw.symm ▸ S.read_template Q ct (lo i) (lo j)
    (rel_at (ft i) (ft j) yt h) (.inr ⟨rfl,lt_at (ft i) pt l⟩)⟩

#print axioms complete
end GapStudy.GapNext.Dynamic

