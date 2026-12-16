import GapNext.BroadNative

/-! Compute every strict score from its physical sender. Contacts crossing a block boundary exist only at the first low row. -/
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

theorem front (e : x<3) (l : x<y) (v : y<cols n) :
    (chart n 1 x y=if x=0 ∧ y=1 then 1 else 0) ∧
    (chart n 0 x y=if x=0 ∨ y<3 then 1 else 0) := by
  obtain ⟨z,s,b,q,r,t⟩ := initial (i:=1) e l.le v
  obtain ⟨w,a,f,g,h,u⟩ := initial (i:=0) e l.le v
  rw [t,u,matches_ten b,matches_ten f,Ten.high_read (by omega) b,Ten.low_read a f,
    Ten.high,Ten.low]
  constructor <;> split_ifs <;> omega

theorem local_low (e : 3≤x) (l : x+off m≤y) (s : y<10+off m) (v : y<cols n) :
    chart n 0 (x+off m) y=Ten.low x (y-off m) := by
  have p : x≤y-off m := by omega
  have w : y-off m<10 := by omega
  have z : y-off m+off m=y := by omega
  exact (congrArg (chart n 0 (x+off m)) z.symm).trans
    ((same_block e p w (z.symm ▸ v) _).trans ((matches_ten w _ _).trans (Ten.low_read p w)))

theorem local_high (e : 3≤x) (l : x+off m<y) (s : y<10+off m) (v : y<cols n) :
    chart n 1 (x+off m) y=Ten.high x (y-off m) := by
  have p : x<y-off m := by omega
  have w : y-off m<10 := by omega
  have z : y-off m+off m=y := by omega
  exact (congrArg (chart n 1 (x+off m)) z.symm).trans
    ((same_block e p.le w (z.symm ▸ v) _).trans ((matches_ten w _ _).trans (Ten.high_read p w)))

theorem later (p : 3≤x) (q : x<10) (r : 3≤y) (s : y<10) (f : m<l)
    (v : y+off l<cols n) :
    chart n 0 (x+off m) (y+off l)=if 4≤x ∧ x≤6 then 0 else 1 := by
  have w := succ_cut (by decide : 3<10) m
  have g : x+off m<3+off (m+1) := by rw [w];exact Nat.add_lt_add_right q _
  rw [read v,previous g r s f, fence_score (fence bad 0 (m+1)) (by omega) g
    (Nat.add_le_add_right r _) (Nat.add_le_add_right s.le _),
    within bad 0 (m+1) le_rfl r s,raised_above _ le_rfl,w,end_seam bad 0 m p q,
    raised_above _ le_rfl,matches_ten s,Ten.low_read r s]
  have b : Ten.low 3 y=2 := rfl
  rw [b]
  rcases (show x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem beyond (p : 3≤x) (q : x<10) (f : 10+off m≤y) (v : y<cols n) :
    chart n 0 (x+off m) y=(if 4≤x ∧ x≤6 then 0 else 1) ∧
    chart n 1 (x+off m) y=0 := by
  obtain ⟨l,z,r,s,rfl⟩ := decompose (by omega : 3≤y)
  have d : m<l := by change 10+m*7≤z+l*7 at f;omega
  refine ⟨later p q r s d v,?_⟩
  rw [read v]
  apply early (by omega) _ r s
  unfold off offset
  omega

#print axioms beyond
end Sixteen
end Broad
end Twin
end GapStudy.GapNext.Leaf
