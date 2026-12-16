import Carry.MixedRun
import OneY.PairPTO.NativeRound

/-! A single-column native block paid at its highest available row.
The whole visible part after any number of copies has exactly the
capped seed's scores on all relevant bands. -/
namespace OneY.PairPTO.Native.Mixed
open Numeric Blocks Window.Relax
variable {r H x y i L : ℕ} {t : ZeroY.Expr}

abbrev EndPay (r H : ℕ) (t : ZeroY.Expr) :=
  Payment (word (power (r+1) (H+1))) (word t) (H+1) (H+1) r H H

theorem left (h : EndPay r H t) (hi : i≤r) :
    scores (word t) i H H=H+1 := by
  rw [← score_agrees h.pre (Nat.lt_succ_self H) i]
  exact power_score (Nat.lt_succ_of_le hi) le_rfl (by omega)

theorem right (h : EndPay r H t) (hi : i<r) :
    scores (word t) i (H+1) (H+1)=H+2 := by
  have d := power_score (Nat.lt_succ_of_lt hi) (le_refl (H+1)) (le_refl _)
  rw [scores,score_diag] at d ⊢
  exact (congrArg Nat.succ (h.tip i hi).height.symm).trans d

theorem along (h : EndPay r H t) (hi : i≤r) (b : ℕ) :
    score (expandedMountain (word t) h.bad i) (H+b) (H+b)=
       if i<r then H+b+1 else H+1 := by
  have a := within h.bad i b (le_refl _) (le_refl _) (Nat.lt_succ_self _)
  simp only [offset,Nat.add_sub_cancel_left,Nat.mul_one] at a
  rw [a]
  split
  · next l =>
    rw [raised_cut _ l,left h hi,right h l,show H+2-(H+1)=1 by omega,Nat.mul_one]
    omega
  · next l => rw [raised_above _ (by omega),left h hi]

theorem firstEdge (h : EndPay r H t) (hi : i≤r) (b : ℕ) :
    score (expandedMountain (word t) h.bad i) (H+b) (H+b+1)=
       if i<r then H+b+1 else H := by
  have a := end_seam h.bad i b (le_refl _) (Nat.lt_succ_self _)
  simp only [offset,Nat.add_sub_cancel_left,Nat.mul_one] at a
  rw [show H+b+1=H+1+b by omega,a,Score.cap]
  by_cases l : i<r
  · have eq : raised (scores (word t) i) H (H+1) r i b H (H+1) =
        raised (scores (word t) i) H (H+1) r i b H H := by
      unfold raised;rw [lower_full h.bad l]
    rw [if_pos l,if_pos l,raised_end h.bad l,right h l,left h hi,eq,
      raised_cut _ l,left h hi,right h l,show H+2-(H+1)=1 by omega,Nat.mul_one]
    omega
  rw [if_neg l,if_neg l,if_pos (by omega : i=r),raised_above _ (by omega)]
  have q : H<scores (word t) r H (H+1) :=
    (score_iff _ (Nat.ne_of_lt (Nat.lt_succ_self _))).mpr (.direct h.bad.1)
  rw [show i=r by omega];exact Nat.min_eq_left q.le

theorem edges (h : EndPay r H t) (hi : i≤r) (hx : H≤x) (xy : x<y) :
    score (expandedMountain (word t) h.bad i) x y =
       if i<r then x+1 else H := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases (Nat.le_of_lt_succ xy).eq_or_lt with e|l
    · subst y
      simpa only [Nat.add_sub_of_le hx] using firstEdge h hi (x-H)
    have p := prior h.bad i (y-H) (p:=x) (by
      simp only [offset,Nat.add_sub_cancel_left,Nat.mul_one];omega)
      (le_refl H) (Nat.lt_succ_self _)
    simp only [offset,Nat.add_sub_cancel_left,Nat.mul_one,←Nat.add_assoc,
      Nat.add_sub_of_le (hx.trans l.le)] at p
    exact p.symm.trans (ih l)

theorem template (h : EndPay r H t) (hi : i≤r) (xy : x≤y) :
    score (expandedMountain (word t) h.bad i) x y = Cap.seed r H i x y := by
  by_cases yH : y<H
  · rw [Blocks.first h.bad i xy (by omega),← score_agrees h.pre (by omega : y<H+1) i,
      power_score (Nat.lt_succ_of_le hi) xy (by omega)]
    unfold Cap.seed;split_ifs <;> omega
  have hy : H≤y := by omega
  by_cases xH : x<H
  · have a := frozen h.bad i (y-H) xH (le_refl H) (Nat.lt_succ_self _)
    simp only [offset,Nat.add_sub_cancel_left,Nat.mul_one,Nat.add_sub_of_le hy] at a
    rw [a,← score_agrees h.pre (Nat.lt_succ_self H) i,
      power_score (Nat.lt_succ_of_le hi) xH.le (by omega)]
    unfold Cap.seed;split_ifs <;> omega
  rcases xy.eq_or_lt with e|e
  · subst x
    have p := along h hi (y-H)
    rw [Nat.add_sub_of_le hy] at p
    rw [p];unfold Cap.seed;split_ifs <;> omega
  rw [edges h hi (by omega) e];unfold Cap.seed;split_ifs <;> omega

#print axioms template
end OneY.PairPTO.Native.Mixed
