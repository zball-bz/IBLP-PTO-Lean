import GapNext.IsleNative

/-! A new group has low heights three, four, four, three and two high edges. All across-group scores vanish. -/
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
theorem front (e : x<7) (l : x<y) (v : y<cols n) :
    chart n 1 x y=Latch.Ten.high x y := by
  obtain ⟨z,_,b,q,r,t⟩ := initial (i:=1) e l.le v
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ b) with b|rfl
  · rw [t,same_ten b,Latch.Ten.high_read (by omega) b,Latch.Ten.high,Latch.Ten.high]
    split_ifs <;> omega
  rw [t,Latch.Ten.high,if_neg (by omega)]
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem prefix_low (e : x<7) (l : x≤y) (v : y<cols n) :
    chart n 0 x y=Latch.Ten.low x y := by
  obtain ⟨z,a,b,q,r,t⟩ := initial (i:=0) e l v
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ b) with b|rfl
  · rw [t,same_ten b,Latch.Ten.low_read a b,Latch.Ten.low,Latch.Ten.low]
    split_ifs <;> omega

  have same : Latch.Ten.low x y=Latch.Ten.low x 10 := by
    unfold Latch.Ten.low;split_ifs <;> omega
  rw [t,same]
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem row0 (p : 7≤x) (l : x<y) (v : y<11) :
    scores (word P) 0 x y = if x=7 ∧ y≤9 then 3 else 1 := by
  rcases (show x=7 ∨ x=8 ∨ x=9 by omega) with rfl|rfl|rfl <;>
    rcases (show y=8 ∨ y=9 ∨ y=10 by omega) with rfl|rfl|rfl <;>
      first | rfl | omega

theorem row1 (p : 7≤x) (l : x<y) (v : y<11) :
    scores (word P) 1 x y = if x=7 ∧ y≤9 then 1 else 0 := by
  rcases (show x=7 ∨ x=8 ∨ x=9 by omega) with rfl|rfl|rfl <;>
    rcases (show y=8 ∨ y=9 ∨ y=10 by omega) with rfl|rfl|rfl <;>
      first | rfl | omega

theorem same (a : 7≤x) (l : x+off m<y) (t : y<11+off m) (v : y<cols n) :
    chart n 0 (x+off m) y = (if x=7 ∧ y≤9+off m then 3 else 1) ∧
    chart n 1 (x+off m) y = (if x=7 ∧ y≤9+off m then 1 else 0) := by
  have p : x<y-off m := by omega
  have q : y-off m<11 := by omega
  have r : y-off m+off m=y := by omega
  have w : y-off m+off m<cols n := by omega
  have z (i : ℕ) := same_block a p.le q w i
  rw [r] at z
  rw [z 0,z 1,row0 a p q,row1 a p q]
  split_ifs <;> omega

theorem later (a : 7≤x) (b : x<11) (p : 11+off m≤y) (v : y<cols n) (i : ℕ) :
    chart n i (x+off m) y=0 := by
  obtain ⟨k,z,t,r,rfl⟩ := decompose (by omega : 7≤y)
  apply beyond (by omega) _ t r v
  unfold off offset at *
  omega

#print axioms same
end Five
end Isle
end Twin
end GapStudy.GapNext.Leaf
