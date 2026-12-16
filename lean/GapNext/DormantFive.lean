import GapNext.DormantBound

/-! Every branch below the five-letter prefix has only the old high edge, temporarily covered by its one outstanding low child. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Dormant
open OneY OneY.Numeric Native
open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s h : ℕ} {β τ : Point (s+1)} {v t : ZeroY.Expr}

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
def five : ZeroY.Expr := ⟨[1,3,4,2,5],by simp [ZeroY.Legal]⟩
def word5 : GeneratedExpr := ⟨five,3,OneY.Star.B_path.trans (path_take OneY.Star.B 5)⟩

theorem shallow5 : Shallow 2 five :=
  NativeY.shallow (OneY.Star.B_path.trans (path_take OneY.Star.B 5))
    (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))

theorem bad5 : BadAt (word five) 1 0 4 3 := ⟨rfl,rfl⟩
theorem root5 : findBadRoot five.values five.legal 4 = some ⟨1,0,3⟩ := by rfl
abbrev sheet (n : ℕ) := scores (word (expand five n))
abbrev cols (n : ℕ) := (expand five n).values.length

theorem old_entry (p : x<3) (e : x≤y) (v : y<cols n) :
    sheet n i x y=scores (word five) i x (min y 3) := by
  rw [sheet,paid_score (t:=five) rfl bad5 root5 n v]
  by_cases a : y<3
  · rw [Nat.min_eq_left a.le,Blocks.first bad5 i e (by omega)]
  have q (b : ℕ) : score (expandedMountain (word five) bad5 i) x (3+Blocks.offset 3 4 b) =
      scores (word five) i x 3 := by
    induction b with
    | zero =>
      rw [Blocks.offset,Nat.zero_mul,Nat.add_zero,Blocks.first bad5 i p.le (by decide)]
    | succ b h =>
      rw [←Blocks.prior bad5 i b (by omega) le_rfl (by decide)]
      exact h
  rw [Nat.min_eq_right (by omega),show y=3+Blocks.offset 3 4 (y-3) by simp [Blocks.offset];omega]
  exact q _

theorem high_entry (p : 3≤x) (e : x<y) (v : y<cols n) : sheet n 1 x y=0 := by
  rw [sheet,paid_score (t:=five) rfl bad5 root5 n v]
  have d : y=3+Blocks.offset 3 4 (y-3) := by simp [Blocks.offset];omega
  rw [d]
  have z := Blocks.early_bound bad5 1 (y-3) p (e.trans_eq d)
  simpa only [Score.cap,lt_self_iff_false,if_false,if_true,Nat.zero_min,Nat.le_zero] using z

theorem only (s : Star (sheet n) (cols n) x y) : x=0 ∧ y=1 := by
  have q := s.hit
  have b := s.lt
  rcases lt_or_ge x 3 with p|p
  · rw [old_entry p b.le s.last] at q
    have a : min y 3 ≤ 3 := min_le_right _ _
    generalize l : min y 3 = j at q a
    have c : x<j := by omega
    have k : x=0 ∧ j=1 := by
      rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with rfl|rfl|rfl <;>
        rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl <;>
        first | omega | exact False.elim (by exact (lt_irrefl 0) q)
    omega
  exact False.elim (q.ne' (high_entry p b s.last))

theorem sleeping5 (n : ℕ) : Sleeping (cols n) (sheet n) := by
  refine ⟨scores_valid _ _ _,?_⟩
  intro x y s
  obtain ⟨rfl,rfl⟩ := only s
  refine ⟨rfl,?_,?_,?_,fun t => by omega,?_⟩
  · rw [old_entry (by decide) (by decide) s.last];rfl
  · rw [old_entry (by decide) (by decide) (s.lt.trans s.last)];rfl
  · rw [old_entry (by decide) (by decide) s.last];rfl
  intro a b p q r l
  rw [old_entry (by omega) r.le l]
  have e : min b 3=2 ∨ min b 3=3 := by omega
  rcases e with e|e <;> rw [e]
  · rw [show a=1 by omega]
    exact ⟨le_rfl,fun z => by omega⟩
  rcases (show a=1 ∨ a=2 by omega) with rfl|rfl <;> exact ⟨Nat.zero_le _,fun _ => rfl⟩

#print axioms sleeping5
end Dormant
end GapStudy.GapNext.Leaf

