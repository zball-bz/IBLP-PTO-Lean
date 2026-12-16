import GapNext.BroadBound

/-! The eleven-letter word ending in sixteen. Its native expansion repeats the seven-column block starting at the fourth column. -/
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

def P : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,16],by simp [ZeroY.Legal]⟩
theorem path : ExpansionPath (.seed 3) P :=
  (OneY.Star.A_path.trans (path_take OneY.Star.A 11)).trans
    (YCertificate.lower _ _ rfl rfl (by decide) (by decide))
def point : GeneratedExpr := ⟨P,3,path⟩

theorem shallow : Shallow 2 P :=
  NativeY.shallow path (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))
theorem bad : BadAt (word P) 0 1 10 3 := ⟨rfl,rfl⟩
theorem root : findBadRoot P.values P.legal 10 = some ⟨0,1,3⟩ := by rfl

theorem matches_ten (v : y<10) (i x : ℕ) : scores (word P) i x y=Ten.board i x y :=
  score_agrees (word_agrees (s:=P) (t:=Ten.expr) (x:=10) (fun j hj => by
    rw [←List.getElem?_take_of_lt hj,←List.getElem?_take_of_lt (l:=Ten.expr.values) hj]
    rfl)) v i
abbrev chart (n : ℕ) := scores (word (expand P n))
abbrev cols (n : ℕ) := (expand P n).values.length
abbrev M (i : ℕ) := expandedMountain (word P) bad i
abbrev off (n : ℕ) := offset 3 10 n

theorem read (v : y<cols n) (i x : ℕ) : chart n i x y = score (M i) x y :=
  paid_score (t:=P) rfl bad root n v

theorem decompose (e : 3≤y) : ∃ m z, 3≤z ∧ z<10 ∧ y=z+off m :=
  ⟨(y-3)/7,3+(y-3)%7,by omega,by omega,by change y=3+(y-3)%7+(y-3)/7*7;omega⟩

theorem previous (f : x<3+off n) (e : 3≤y) (l : y<10) (q : n≤m) (i : ℕ) :
    score (M i) x (y+off m)=score (M i) x (y+off n) := by
  induction q with
  | refl => rfl
  | @step m q ih =>
    have ff : x<3+off m := f.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _)
    exact (prior bad i m ff e l).symm.trans ih

theorem initial (p : x<3) (e : x≤y) (v : y<cols n) :
    ∃ z, x≤z ∧ z<10 ∧ (y<3 → z=y) ∧ (3≤y → 3≤z) ∧
      chart n i x y=scores (word P) i x z := by
  rw [read v]
  rcases lt_or_ge y 3 with a|a
  · exact ⟨y,e,by omega,by simp,by omega,Blocks.first bad i e (by omega)⟩
  obtain ⟨m,z,q,r,rfl⟩ := decompose a
  exact ⟨z,by omega,r,by omega,fun _ => q,(previous (n:=0) p q r (Nat.zero_le m) i).trans
    (Blocks.first bad i (by omega) r)⟩

theorem early (e : 3≤x) (p : x<3+off m) (w : 3≤z) (v : z<10) :
    score (M 1) x (z+off m)=0 := by
  rw [fence_score (fence bad 1 m) e p (by unfold off at *;omega) (by unfold off at *;omega)]
  have b := early_bound bad 1 m e p
  have t : score (M 1) x (3+off m)=0 := by
    exact Nat.eq_zero_of_le_zero (b.trans (min_le_left _ _))
  rw [t,Nat.zero_min]

theorem same_block (p : 3≤x) (q : x≤y) (r : y<10) (l : y+off m<cols n) (i : ℕ) :
    chart n i (x+off m) (y+off m)=scores (word P) i x y := by
  rw [read l,within bad i m p q r,raised_above _ (Nat.zero_le _)]

#print axioms same_block
end Sixteen
end Broad
end Twin
end GapStudy.GapNext.Leaf
