import GapNext.ShutterDebt

/-! Pay at the last hub. Its right copy is now read from each older hub at the full old height, while the second child reaches the seam at row one. -/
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
namespace Twelve
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem payer (n : ℕ) :
    findBadRoot (top n).values (top n).legal (endAt n)=some ⟨0,1,hub n⟩ := by
  cases f : findBadRoot (top n).values (top n).legal (endAt n) with
  | none =>
    have eq := (word (top n)).rootsOne _ ((findBadRoot_none_iff _ _ _).mp f)
    have gt : 1<(word (top n)).row.value (endAt n) := badAt_value_gt_one (charge n)
    omega
  | some z =>
    exact congrArg some (rootAddress_unique (w:=⟨0,1,hub n⟩)
      (findBadRoot_sound _ _ _ f).2 (charge n))

abbrev wake (n : ℕ) := expand (top n) 1
abbrev board (n : ℕ) := scores (word (wake n))
abbrev roof (n : ℕ) := (wake n).values.length

theorem extent (n : ℕ) : roof n=endAt n+3 := by
  change (expandValues (top n).values (top n).legal 1).length=_
  have e : (top n).values.length-1=endAt n := by rw [width];rfl
  have r := payer n
  rw [← e] at r
  rw [expandValues_of_badRoot _ _ _ r,reconstructedValues_length,e]
  simp only [Nat.one_mul]
  unfold hub endAt;omega

theorem end_lt (n : ℕ) : endAt n<roof n := by rw [extent];omega

theorem keep (l : x≤y) (v : y<endAt n) (i : ℕ) : board n i x y=chart n i x y := by
  have e : y<roof n := v.trans (end_lt n)
  rw [board,wake,paid_score (width n) (charge n) (payer n) 1 e,
    Blocks.first (charge n) i l v]
  exact aligned v.le _ _

theorem seam (n : ℕ) : board n 0 (last n) (endAt n)=1 := by
  have e : endAt n+offset (hub n) (endAt n) 0=endAt n := by simp [offset]
  rw [board,wake,paid_score (width n) (charge n) (payer n) 1 (end_lt n)]
  conv_lhs => arg 3;rw [←e]
  have b : hub n<last n := by unfold hub last;omega
  have a : last n<endAt n := by unfold last endAt;omega
  have p := end_seam (charge n) 0 0 b.le a
  rw [show last n+offset (hub n) (endAt n) 0=last n by simp [offset]] at p
  rw [p,raised_zero]
  have f := (aligned (n:=n) (y:=endAt n) le_rfl 0 _).trans (lone le_rfl b a)
  exact congrArg (min 1) f

theorem older (l : m<n) : board n 0 (hub m) (endAt n)=3+m := by
  have a : hub m<hub n := by unfold hub off offset;omega
  have q : hub n<endAt n := by unfold hub endAt;omega
  rw [board,wake,paid_score (width n) (charge n) (payer n) 1 (end_lt n)]
  have p := prior (charge n) 0 0 (show hub m<hub n+offset _ _ 0 from lt_of_lt_of_le a (Nat.le_add_right _ _)) le_rfl q
  have r : hub n+offset (hub n) (endAt n) 1=endAt n := by simp only [offset,Nat.one_mul];omega
  rw [r,show hub n+offset (hub n) (endAt n) 0=hub n by simp [offset]] at p
  rw [←p]
  exact (Blocks.first (charge n) 0 a.le q).trans
    ((aligned q.le _ _).trans (full l.le le_rfl))

#print axioms older
end Twelve
end Shutter
end Twin
end GapStudy.GapNext.Leaf
