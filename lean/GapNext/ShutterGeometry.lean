import GapNext.ShutterRows

/-! A repeated three-column unit has heights three, four, four. Its only two high contacts come from its first column. -/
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

abbrev Spawn (x y : ℕ) : Prop :=
    7≤x ∧ (x-7)%3=0 ∧ y≤x+2

theorem offset_hub (s : 7≤x) (r : x<10) :
    (x+off m-7)%3=0 ↔ x=7 := by unfold off offset;omega

theorem stars (l : x<y) (v : y<cols n) :
    chart n 1 x y=(if x=0 ∧ y=1 ∨ x=3 ∧ y≤5 ∨ Spawn x y then 1 else 0) := by
  classical
  rcases lt_or_ge x 7 with e|e
  · rw [front e l v,Ten.high]
    unfold Spawn;split_ifs <;> omega
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  unfold Spawn
  simp only [offset_hub a b]
  rcases lt_or_ge y (10+off m) with f|f
  · rw [local_high a l f v,Ten.high]
    split_ifs <;> omega
  rw [(beyond a b f v).2];split_ifs <;> omega

theorem live (l : x<y) (v : y<cols n) :
    0<chart n 0 x y ↔ x=0 ∨ x=1 ∧ y=2 ∨ x=3 ∨ 4≤x ∧ y≤6 ∨ 7≤x := by
  rcases lt_or_ge x 7 with e|e
  · rw [prefix_low e l.le v,Ten.low]
    split_ifs <;> omega
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  rcases lt_or_ge y (10+off m) with f|f
  · rw [local_low a l.le f v,Ten.low]
    split_ifs <;> omega
  rw [(beyond a b f v).1];omega

theorem wide (l : x<y) (v : y<cols n) :
    1<chart n 0 x y ↔ x=3 ∨ Spawn x y := by
  rcases lt_or_ge x 7 with e|e
  · rw [prefix_low e l.le v,Ten.low]
    unfold Spawn;split_ifs <;> omega
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  unfold Spawn
  simp only [offset_hub a b]
  rcases lt_or_ge y (10+off m) with f|f
  · rw [local_low a l.le f v,Ten.low]
    split_ifs <;> omega
  rw [(beyond a b f v).1];omega

theorem tail_height (e : 7≤x) (v : x<cols n) :
    chart n 0 x x=(if (x-7)%3=0 then 3 else 4) := by
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  simp only [offset_hub a b]
  rw [local_low a le_rfl (by omega) v,Ten.low]
  split_ifs <;> omega

#print axioms wide
end Eleven
end Shutter
end Twin
end GapStudy.GapNext.Leaf
