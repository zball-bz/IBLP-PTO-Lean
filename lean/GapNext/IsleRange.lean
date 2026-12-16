import GapNext.IsleCore

/-! Every exceptional endpoint ends a complete component. Its distance from the common root is unbounded over the fundamental sequence. -/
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
namespace Five
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem source (s : Second (cols n) (chart n) z) :
    z=5 ∨ (9≤z ∧ (z-7)%4=2) := by
  obtain ⟨p,t,g⟩ := s
  obtain ⟨f,a,_⟩ := at_star g.first
  obtain ⟨v,b,_⟩ := at_star g.last
  have l := g.lt
  unfold Spawn at *
  omega


theorem only (s : Hazard (cols n) (chart n) z x p) :
    p=3 ∧ x=z+1 ∧ (x=6 ∨ 10≤x ∧ (x-7)%4=3) := by
  have f := s.lt
  have a := s.left
  have t := (wide (a.trans_lt f) s.last).mp s.wide
  have w := (live f s.last).mp s.live
  have := source s.second
  unfold Spawn at *
  omega

theorem family (n : ℕ) : Soft (cols n) (cols n) (chart n) := by
  refine ⟨core n,?_⟩
  intro z x p h
  obtain ⟨rfl,d,k⟩ := only h
  have m := h.last
  refine ⟨by omega,by omega,?_,?_,?_,?_,fun t => (Bool.false_ne_true t.1).elim⟩
  · rcases k with rfl|w
    · rw [prefix_low (by decide) le_rfl m];rfl
    rw [tail_height (by omega) m,if_pos (by omega)]
  · intro y a b
    rw [prefix_low (by decide) a (b.trans_lt m)]
    rfl
  · intro y a b
    rw [stars (by omega) b]
    unfold Spawn;split <;> omega
  intro i y f g r v
  exact Nat.eq_zero_of_not_pos fun l => by rw [live (g.trans_lt r) v] at l;omega

#print axioms family
end Five
end Isle
end Twin
end GapStudy.GapNext.Leaf
