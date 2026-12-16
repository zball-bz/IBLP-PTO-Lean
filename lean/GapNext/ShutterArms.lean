import GapNext.ShutterCoreTable

/-! The only root responsible for a hazard anywhere on an initial branch is column three. The four-column prefix shields it from higher activation. -/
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

namespace Shutter
open Latch
namespace Eleven
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem source (s : Second (cols n) (chart n) z) :
    z=5 ∨ (9≤z ∧ (z-7)%3=2) := by
  obtain ⟨p,t,g⟩ := s
  obtain ⟨f,a,_⟩ := at_star g.first
  obtain ⟨v,b,_⟩ := at_star g.last
  have l := g.lt
  unfold Spawn at *
  omega

theorem only (s : Hazard (cols n) (chart n) z x p) :
    p=3 ∧ 6≤x := by
  have f := s.lt
  have a := s.left
  have t := (wide (a.trans_lt f) s.last).mp s.wide
  have := source s.second
  unfold Spawn at *
  omega

theorem guard (v : 6<cols n) : Seal (cols n) (chart n) 3 6 := by
  refine ⟨by decide,?_,?_⟩
  · intro y l t
    rw [stars (by omega) t]
    unfold Spawn
    split <;> omega
  intro i y f h g l w
  have a := (live (by omega) l).mp w
  obtain rfl : y=6 := by omega
  rw [prefix_low (by omega) (by omega) v,prefix_low (by decide) le_rfl v]
  rcases (show i=4 ∨ i=5 by omega) with rfl|rfl <;> decide

theorem family (n : ℕ) : Dry (cols n) (chart n) := by
  refine ⟨core n,?_,?_⟩
  · intro p x y h l v w _
    rw [wide (h.trans l) v] at w
    rw [wide h (l.trans v)]
    unfold Spawn at *
    omega
  intro z x p e
  obtain ⟨rfl,a⟩ := only e
  have v := a.trans_lt e.last
  rw [prefix_low (by decide) le_rfl (by omega)]
  exact ⟨rfl,6,a,guard v⟩

#print axioms family
end Eleven
end Shutter
end Twin
end GapStudy.GapNext.Leaf
