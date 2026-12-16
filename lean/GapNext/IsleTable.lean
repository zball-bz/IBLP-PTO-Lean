import GapNext.IsleCells

/-! The upper graph and the low-row intervals of each four-column unit. -/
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

abbrev Spawn (x y : ℕ) : Prop := 7≤x ∧ (x-7)%4=0 ∧ y≤x+2

theorem stars (l : x<y) (v : y<cols n) :
    chart n 1 x y=(if x=0 ∧ y=1 ∨ x=3 ∧ y≤5 ∨ Spawn x y then 1 else 0) := by
  rcases lt_or_ge x 7 with e|e
  · rw [front e l v,Latch.Ten.high]
    unfold Spawn;split_ifs <;> omega
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  unfold Spawn
  rcases lt_or_ge y (11+off m) with f|f
  · rw [(same a l f v).2]
    unfold off offset at *
    split_ifs <;> omega
  rw [later a b f v];unfold off offset at *;split_ifs <;> omega

theorem live (l : x<y) (v : y<cols n) :
    0<chart n 0 x y ↔ x=0 ∨ x=1 ∧ y=2 ∨ x=3 ∨ 4≤x ∧ y≤6 ∨
    (7≤x ∧ (x-7)/4=(y-7)/4) := by
  rcases lt_or_ge x 7 with e|e
  · rw [prefix_low e l.le v,Latch.Ten.low]
    split_ifs <;> omega
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  rcases lt_or_ge y (11+off m) with f|f
  · rw [(same a l f v).1]
    unfold off offset at *
    split_ifs <;> omega
  rw [later a b f v];unfold off offset at *;omega

theorem wide (l : x<y) (v : y<cols n) :
    1<chart n 0 x y ↔ x=3 ∨ Spawn x y := by
  rcases lt_or_ge x 7 with e|e
  · rw [prefix_low e l.le v,Latch.Ten.low]
    unfold Spawn;split_ifs <;> omega
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  unfold Spawn
  rcases lt_or_ge y (11+off m) with f|f
  · rw [(same a l f v).1]
    unfold off offset at *
    split_ifs <;> omega
  rw [later a b f v];unfold off offset at *;omega

theorem tail_height (e : 7≤x) (v : x<cols n) :
    chart n 0 x x=(if (x-7)%4=0 ∨ (x-7)%4=3 then 3 else 4) := by
  obtain ⟨m,z,a,b,rfl⟩ := decompose e
  rw [same_block a le_rfl b v]
  unfold off offset
  rcases (show z=7 ∨ z=8 ∨ z=9 ∨ z=10 by omega) with rfl|rfl|rfl|rfl
  · rw [if_pos (by omega)];rfl
  · rw [if_neg (by omega)];rfl
  · rw [if_neg (by omega)];rfl
  rw [if_pos (by omega)];rfl
#print axioms live
end Five
end Isle
end Twin
end GapStudy.GapNext.Leaf
