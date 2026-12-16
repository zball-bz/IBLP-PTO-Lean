import GapNext.FanBound

/-! The genuine expansion of (1,3,4,2,5,8) produces a row of adjacent upper stars whose low heights grow by one in each block. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Six
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def six : ZeroY.Expr := ⟨[1,3,4,2,5,8],by simp [ZeroY.Legal]⟩
def word6 : GeneratedExpr := ⟨six,3,OneY.Star.B_path.trans (path_take OneY.Star.B 6)⟩
theorem shallow : Shallow 2 six :=
  NativeY.shallow (OneY.Star.B_path.trans (path_take OneY.Star.B 6))
    (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))
theorem bad : BadAt (word six) 1 0 5 3 := ⟨rfl,rfl⟩
theorem root : findBadRoot six.values six.legal 5 = some ⟨1,0,3⟩ := by rfl

abbrev chart (n : ℕ) := scores (word (expand six n))
abbrev cols (n : ℕ) := (expand six n).values.length
abbrev M (i : ℕ) := expandedMountain (word six) bad i
abbrev off (n : ℕ) := offset 3 5 n

theorem read (v : y<cols n) (i x : ℕ) : chart n i x y = score (M i) x y :=
  paid_score (t:=six) rfl bad root n v

theorem decompose (e : 3≤y) : ∃ m z, 3≤z ∧ z<5 ∧ y=z+off m :=
  ⟨(y-3)/2,3+(y-3)%2,by omega,by omega,by change y=3+(y-3)%2+(y-3)/2*2;omega⟩

theorem previous (f : x<3+off n) (e : 3≤y) (l : y<5) (q : n≤m) (i : ℕ) :
    score (M i) x (y+off m)=score (M i) x (y+off n) := by
  induction q with
  | refl => rfl
  | @step m q ih =>
    have ff : x<3+off m := f.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _)
    exact (prior bad i m ff e l).symm.trans ih

theorem initial (p : x<3) (e : x≤y) (v : y<cols n) :
    ∃ z, x≤z ∧ z<5 ∧ (y<3 → z=y) ∧ (3≤y → 3≤z) ∧
      chart n i x y=scores (word six) i x z := by
  rw [read v]
  rcases lt_or_ge y 3 with a|a
  · exact ⟨y,e,by omega,by simp,by omega,Blocks.first bad i e (by omega)⟩
  obtain ⟨m,z,q,r,rfl⟩ := decompose a
  exact ⟨z,by omega,r,by omega,fun _ => q,(previous (n:=0) p q r (Nat.zero_le m) i).trans
    (Blocks.first bad i (by omega) r)⟩

theorem early (e : 3≤x) (p : x<3+off m) (w : 3≤z) (v : z<5) :
    score (M 1) x (z+off m)=0 := by
  rw [fence_score (fence bad 1 m) e p (by unfold off at *;omega) (by unfold off at *;omega)]
  have b := early_bound bad 1 m e p
  have t : score (M 1) x (3+off m)=0 := by
    simpa only [Score.cap,lt_self_iff_false,if_false,if_true,Nat.zero_min,Nat.le_zero] using b
  rw [t,Nat.zero_min]

theorem high_left (z : 3+off m<cols n) :
    chart n 0 (3+off m) (3+off m)=2+m := by
  rw [read z,within bad 0 m le_rfl le_rfl (by decide),
    raised_cut _ (by decide : 0<1)]
  change 2+m*(3-2)=2+m
  rw [show 3-2=1 by rfl,Nat.mul_one]

theorem high_right (z : 4+off m<cols n) :
    chart n 0 (4+off m) (4+off m)=3+m := by
  rw [read z,within bad 0 m (by decide) le_rfl (by decide),raised]
  rw [if_pos ⟨⟨by decide,by decide,by exact (le_rfl : 2≤2)⟩,by exact (show 2≤3 by decide)⟩]
  change 3+m*(3-2)=3+m
  rw [show 3-2=1 by rfl,Nat.mul_one]

#print axioms high_right
end Six
end Fan
end GapStudy.GapNext.Leaf

