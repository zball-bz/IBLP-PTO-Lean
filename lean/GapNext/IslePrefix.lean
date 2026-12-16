import GapNext.IsleOrigin

/-! A sealed segment ending before the terminal keeps its boundary, including its exact distance. -/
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

theorem before_edge (a : b<x) (l : x<u)
    (g : ∀ {y}, x<y → y<u+1 → D 0 b y=0)
    (m : x<y) (v : y<u+(u-c)+1) : D.copy c u k j 0 b y=0 := by
  rcases lt_or_ge y u with r|r
  · rw [Scores.copy,Score.copy_internal r]
    exact g m (r.trans H.un)
  obtain ⟨z,rfl,h,p⟩ := H.old_of_large r v
  exact Nat.eq_zero_of_not_pos fun q => (H.across (a.trans l) h p q).ne' (g l H.un)

theorem self_edge (l : x<u) (g : ∀ {y}, x<y → y<u+1 → D 0 x y=0)
    (m : x<y) (v : y<u+(u-c)+1) : D.copy c u k j 0 x y=0 :=
  H.frozen_sink l g m v

theorem roof (e : Hazard (u+1) D z x p) (l : x<u)
    (q : x≤y) (r : y<u+(u-c)+1) : D.copy c u k j 1 p y=0 := by
  have g := H.chart.rule e
  have h := e.left.trans_lt e.lt
  rcases lt_or_ge y u with v|v
  · rw [Scores.copy,Score.copy_internal v]
    exact g.roof q (v.trans H.un)
  obtain ⟨b,rfl,a,w⟩ := H.old_of_large v r
  rcases H.sides e with d|d
  · rw [Scores.copy,Score.copy_cross H.lt d (h.trans l) a,Score.seam,H.up_cap,
      Nat.zero_min,Nat.zero_min]
  rw [←old_of_lt (u:=u) (h.trans d),Scores.copy,Score.copy_old H.lt (h.le.trans (d.le.trans a)),
    Score.updated_above (Nat.le_of_lt_succ H.tier)]
  exact g.roof (d.le.trans a) w

theorem before_block (e : Hazard (u+1) D z x p) (l : x<u) :
    Block δ (u+(u-c)+1) (D.copy c u k j) z x p tight := by
  have g := H.chart.rule e
  refine ⟨g.pos,g.endAt,?_,?_,fun q r => H.roof e l q r,?_,?_⟩
  · rw [Scores.copy,Score.copy_internal l,g.hi]
  · intro y f r
    rw [Scores.copy,Score.copy_internal (r.trans_lt l),g.span f r]
  · intro i y p' q f r
    rcases q.lt_or_eq with q|rfl
    · exact H.before_edge q l (g.sink p' q.le) f r
    exact H.self_edge l (g.sink p' le_rfl) f r
  intro d w h p' q y f r
  rw [Scores.copy,Score.copy_internal l] at q
  exact H.before_edge p' l (g.protect d (H.prefix_second h (p'.trans l)) p' q) f r

#print axioms before_block
end Step

end Isle
end Twin
end GapStudy.GapNext.Leaf
