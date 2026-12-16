import GapNext.TwinBound

/-! Actual expansion of (1,3,4,2,5,8,10). Each copy adds three columns, with all lower heights preserved. -/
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

namespace Seven
open OneY OneY.Numeric Native Blocks
open OneY.Star (B)
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem shallow : Shallow 2 B :=
  NativeY.shallow OneY.Star.B_path
    (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))
theorem bad : BadAt (word B) 0 1 6 3 := ⟨rfl,rfl⟩
theorem root : findBadRoot B.values B.legal 6 = some ⟨0,1,3⟩ := by rfl

abbrev chart (n : ℕ) := scores (word (expand B n))
abbrev cols (n : ℕ) := (expand B n).values.length
abbrev M (i : ℕ) := expandedMountain (word B) bad i
abbrev off (n : ℕ) := offset 3 6 n

theorem read (v : y<cols n) (i x : ℕ) : chart n i x y = score (M i) x y :=
  paid_score (t:=B) rfl bad root n v

theorem decompose (e : 3≤y) : ∃ m z, 3≤z ∧ z<6 ∧ y=z+off m :=
  ⟨(y-3)/3,3+(y-3)%3,by omega,by omega,by change y=3+(y-3)%3+(y-3)/3*3;omega⟩

theorem previous (f : x<3+off n) (e : 3≤y) (l : y<6) (q : n≤m) (i : ℕ) :
    score (M i) x (y+off m)=score (M i) x (y+off n) := by
  induction q with
  | refl => rfl
  | @step m q ih =>
    have ff : x<3+off m := f.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _)
    exact (prior bad i m ff e l).symm.trans ih

theorem initial (p : x<3) (e : x≤y) (v : y<cols n) :
    ∃ z, x≤z ∧ z<6 ∧ (y<3 → z=y) ∧ (3≤y → 3≤z) ∧
      chart n i x y=scores (word B) i x z := by
  rw [read v]
  rcases lt_or_ge y 3 with a|a
  · exact ⟨y,e,by omega,by simp,by omega,Blocks.first bad i e (by omega)⟩
  obtain ⟨m,z,q,r,rfl⟩ := decompose a
  exact ⟨z,by omega,r,by omega,fun _ => q,(previous (n:=0) p q r (Nat.zero_le m) i).trans
    (Blocks.first bad i (by omega) r)⟩

theorem early (e : 3≤x) (p : x<3+off m) (w : 3≤z) (v : z<6) :
    score (M 1) x (z+off m)=0 := by
  rw [fence_score (fence bad 1 m) e p (by unfold off at *;omega) (by unfold off at *;omega)]
  have b := early_bound bad 1 m e p
  have t : score (M 1) x (3+off m)=0 := by
    exact Nat.eq_zero_of_le_zero (b.trans (min_le_left _ _))
  rw [t,Nat.zero_min]

theorem same_block (p : 3≤x) (q : x≤y) (r : y<6) (l : y+off m<cols n) (i : ℕ) :
    chart n i (x+off m) (y+off m)=scores (word B) i x y := by
  rw [read l,within bad i m p q r,raised_above _ (Nat.zero_le _)]

#print axioms same_block
end Seven
end Twin
end GapStudy.GapNext.Leaf
