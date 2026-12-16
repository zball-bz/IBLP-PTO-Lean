import GapNext.ShutterRoute

/-! The first genuine payment of the eleven-letter prefix is at column seven and row two. Its repeated unit has width three. -/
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

abbrev P := (headAt 11).val
theorem path : ExpansionPath (.seed 3) P :=
  OneY.Star.A_path.trans (path_take OneY.Star.A 11)
theorem shallow : Shallow 2 P :=
  NativeY.shallow path (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))
theorem bad : BadAt (word P) 0 1 10 7 := ⟨rfl,rfl⟩
theorem root : findBadRoot P.values P.legal 10 = some ⟨0,1,7⟩ := by rfl

theorem matches_ten (v : y<10) (i x : ℕ) : scores (word P) i x y=Ten.board i x y :=
  score_agrees (word_agrees (s:=P) (t:=Ten.expr) (x:=10) (fun j hj => by
    rw [←List.getElem?_take_of_lt hj,←List.getElem?_take_of_lt (l:=Ten.expr.values) hj]
    rfl)) v i
abbrev chart (n : ℕ) := scores (word (expand P n))
abbrev cols (n : ℕ) := (expand P n).values.length
abbrev M (i : ℕ) := expandedMountain (word P) bad i

abbrev off (n : ℕ) := offset 7 10 n

theorem read (v : y<cols n) (i x : ℕ) : chart n i x y = score (M i) x y :=
  paid_score (t:=P) rfl bad root n v

theorem decompose (e : 7≤y) : ∃ m z, 7≤z ∧ z<10 ∧ y=z+off m :=
  ⟨(y-7)/3,7+(y-7)%3,by omega,by omega,by change y=7+(y-7)%3+(y-7)/3*3;omega⟩

theorem previous (f : x<7+off n) (e : 7≤y) (l : y<10) (q : n≤m) (i : ℕ) :
    score (M i) x (y+off m)=score (M i) x (y+off n) := by
  induction q with
  | refl => rfl
  | @step m q ih =>
    have ff : x<7+off m := f.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _)
    exact (prior bad i m ff e l).symm.trans ih

theorem initial (p : x<7) (e : x≤y) (v : y<cols n) :
    ∃ z, x≤z ∧ z<10 ∧ (y<7 → z=y) ∧ (7≤y → 7≤z) ∧
      chart n i x y=scores (word P) i x z := by
  rw [read v]
  rcases lt_or_ge y 7 with a|a
  · exact ⟨y,e,by omega,by simp,by omega,Blocks.first bad i e (by omega)⟩
  obtain ⟨m,z,q,r,rfl⟩ := decompose a
  exact ⟨z,by omega,r,by omega,fun _ => q,(previous (n:=0) p q r (Nat.zero_le m) i).trans
    (Blocks.first bad i (by omega) r)⟩

theorem early (e : 7≤x) (p : x<7+off m) (w : 7≤z) (v : z<10) :
    score (M 1) x (z+off m)=0 := by
  rw [fence_score (fence bad 1 m) e p (by unfold off at *;omega) (by unfold off at *;omega)]
  have b := early_bound bad 1 m e p
  have t : score (M 1) x (7+off m)=0 := by
    exact Nat.eq_zero_of_le_zero (b.trans (min_le_left _ _))
  rw [t,Nat.zero_min]

theorem same_block (p : 7≤x) (q : x≤y) (r : y<10) (l : y+off m<cols n) (i : ℕ) :
    chart n i (x+off m) (y+off m)=scores (word P) i x y := by
  rw [read l,within bad i m p q r,raised_above _ (Nat.zero_le _)]


#print axioms same_block
end Eleven
end Shutter
end Twin
end GapStudy.GapNext.Leaf
