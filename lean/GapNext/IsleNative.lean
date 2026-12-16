import GapNext.IsleBound

/-! The word obtained by appending five to the prefix ending in sixteen has a first-row payment from column seven. The final group has width four. -/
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

def P : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,16,5],by simp [ZeroY.Legal]⟩
theorem path : ExpansionPath (.seed 3) P :=
  Broad.Obstruction.generated.trans (YCertificate.lower _ _ rfl rfl (by decide) (by decide))
def point : GeneratedExpr := ⟨P,3,path⟩
theorem shallow : Shallow 2 P :=
  NativeY.shallow path (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))
theorem bad : BadAt (word P) 0 0 11 7 := ⟨rfl,rfl⟩
theorem root : findBadRoot P.values P.legal 11 = some ⟨0,0,7⟩ := by rfl

theorem same_ten (v : y<10) (i x : ℕ) : scores (word P) i x y=Latch.Ten.board i x y :=
  score_agrees (word_agrees (s:=P) (t:=Latch.Ten.expr) (x:=10) (fun j hj => by
    rw [←List.getElem?_take_of_lt hj,←List.getElem?_take_of_lt (l:=Latch.Ten.expr.values) hj]
    rfl)) v i

abbrev chart (n : ℕ) := scores (word (expand P n))
abbrev cols (n : ℕ) := (expand P n).values.length
abbrev M (i : ℕ) := expandedMountain (word P) bad i

abbrev off (n : ℕ) := offset 7 11 n

theorem read (v : y<cols n) (i x : ℕ) : chart n i x y = score (M i) x y :=
  paid_score (t:=P) rfl bad root n v

theorem decompose (e : 7≤y) : ∃ m z, 7≤z ∧ z<11 ∧ y=z+off m :=
  ⟨(y-7)/4,7+(y-7)%4,by omega,by omega,by change y=7+(y-7)%4+(y-7)/4*4;omega⟩

theorem previous (f : x<7+off n) (e : 7≤y) (l : y<11) (q : n≤m) (i : ℕ) :
    score (M i) x (y+off m)=score (M i) x (y+off n) := by
  induction q with
  | refl => rfl
  | @step m q ih =>
    have ff : x<7+off m := f.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _)
    exact (prior bad i m ff e l).symm.trans ih

theorem initial (p : x<7) (e : x≤y) (v : y<cols n) :
    ∃ z, x≤z ∧ z<11 ∧ (y<7 → z=y) ∧ (7≤y → 7≤z) ∧
      chart n i x y=scores (word P) i x z := by
  rw [read v]
  rcases lt_or_ge y 7 with a|a
  · exact ⟨y,e,by omega,by simp,by omega,Blocks.first bad i e (by omega)⟩
  obtain ⟨m,z,q,r,rfl⟩ := decompose a
  exact ⟨z,by omega,r,by omega,fun _ => q,(previous (n:=0) p q r (Nat.zero_le m) i).trans
    (Blocks.first bad i (by omega) r)⟩


theorem same_block (p : 7≤x) (q : x≤y) (r : y<11) (l : y+off m<cols n) (i : ℕ) :
    chart n i (x+off m) (y+off m)=scores (word P) i x y := by
  rw [read l,within bad i m p q r,raised_above _ (Nat.zero_le _)]

theorem beyond (p : 7≤x) (q : x<7+off m) (r : 7≤y) (l : y<11)
    (v : y+off m<cols n) (i : ℕ) : chart n i x (y+off m)=0 := by
  rw [read v,fence_score (fence bad i m) p q (Nat.add_le_add_right r _) (Nat.add_le_add_right l.le _)]
  have b := early_bound bad i m p q
  have t : score (M i) x (7+off m)=0 := by
    apply Nat.eq_zero_of_le_zero
    refine b.trans ((min_le_left _ _).trans ?_)
    simp [Score.cap]
  rw [t,Nat.zero_min]

#print axioms beyond
end Five
end Isle
end Twin
end GapStudy.GapNext.Leaf
