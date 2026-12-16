import GapNext.BroadRows

/-! Classification of the only contact patterns relevant to an exception. Every upper contact is internal to one block, and every wide low edge starts at its first or fifth column. -/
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
namespace Sixteen
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem positive (p : 3≤x) (q : x<10) (l : x+off m<y) (v : y<cols n) :
    0<chart n 0 (x+off m) y ↔ x=3 ∨ 7≤x ∨ y≤6+off m := by
  rcases lt_or_ge y (10+off m) with t|t
  · rw [local_low p l.le t v,Ten.low]
    split_ifs <;> omega
  rw [(beyond p q t v).1]
  split <;> omega

theorem wide (p : x<y) (v : y<cols n) (h : 1<chart n 0 x y) :
    ∃ m, (x=3+off m ∨ x=7+off m) ∧ y<10+off m := by
  rcases lt_or_ge x 3 with q|q
  · rw [(front q p v).2] at h
    split at h <;> omega
  obtain ⟨m,z,f,g,rfl⟩ := decompose q
  rcases lt_or_ge y (10+off m) with t|t
  · rw [local_low f p.le t v,Ten.low] at h
    exact ⟨m,by split_ifs at h <;> omega,t⟩
  rw [(beyond f g t v).1] at h
  split at h <;> omega

theorem stars (s : Star (chart n) (cols n) x y) :
    x=0 ∧ y=1 ∨ ∃ m, (x=3+off m ∨ x=7+off m) ∧ (y=x+1 ∨ y=x+2) := by
  have l := s.lt
  have v := s.last
  have r := s.hit
  rcases lt_or_ge x 3 with p|p
  · rw [(front p l v).1] at r
    split at r <;> omega
  right
  obtain ⟨m,z,f,g,rfl⟩ := decompose p
  rcases lt_or_ge y (10+off m) with t|t
  · rw [local_high f l t v,Ten.high] at r
    exact ⟨m,by split at r <;> omega,by split at r <;> omega⟩
  exact False.elim (r.ne' (beyond f g t v).2)

theorem second_col (s : Second (cols n) (chart n) z) : ∃ m, z=5+off m ∨ z=9+off m := by
  obtain ⟨a,t,e⟩ := s
  have := e.first.lt
  have := e.lt
  rcases stars e.last with h|⟨m,w,q⟩
  · omega
  exact ⟨m,by omega⟩

theorem front_height (f : x≤1) (v : x<cols n) :
    chart n 0 x x=if x=0 then 1 else 2 := by
  rw [read v,Blocks.first bad _ le_rfl (by omega)]
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> rfl

theorem hub (e : x=3+off m ∨ x=7+off m) (v : x<cols n) : 1<chart n 0 x x := by
  rcases e with rfl|rfl <;> rw [same_block (by decide) le_rfl (by decide) v,matches_ten (by decide),
    Ten.low_read le_rfl (by decide)]
  · exact (show 1<2 by decide)
  exact (show 1<3 by decide)

#print axioms wide
end Sixteen
end Broad
end Twin
end GapStudy.GapNext.Leaf
