import GapNext.ShutterUnit

/-! The hub of every earlier unit reaches the next hub at its entire low height. These are genuine diagonal heights, with no extra offset. -/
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

theorem next (h : m<n) : chart n 0 (hub m) (hub (m+1))=3+m := by
  have z : hub (m+1)<cols n := by rw [length];unfold hub off offset;omega
  have s : hub (m+1)=12+off m := by unfold hub off offset;omega
  rw [s] at z ⊢
  unfold hub
  rw [read z,end_seam bad 0 m le_rfl (by decide),Score.cap,if_pos (by decide : 0<1),raised,
    if_pos ⟨⟨by decide,by decide,by exact (le_rfl : 3≤3)⟩,show 3≤4 by decide⟩,
    raised,if_pos ⟨⟨by decide,by decide,by exact (le_rfl : 3≤3)⟩,show 3≤3 by decide⟩]
  change min (4+m*(4-3)) (3+m*(4-3))=3+m
  rw [show 4-3=1 by rfl,Nat.mul_one]
  omega

theorem full (h : m≤l) (v : l≤n) : chart n 0 (hub m) (hub l)=3+m := by
  induction h with
  | refl => exact level v
  | @step l h ih =>
    change m≤l at h
    have t := ih (by omega)
    have r := next (show l<n by omega)
    have q := ((scores_valid (word (expand U n)) 2 (cols n)).layer (by decide : 0<2)).same_le
      (show hub m≤hub l by unfold hub off offset;omega)
      (show hub l≤hub (l+1) by unfold hub off offset;omega)
      (show hub (l+1)<cols n by rw [length];unfold hub off offset;omega)
    change min (chart n 0 (hub m) (hub l)) (chart n 0 (hub l) (hub (l+1))) =
      min (chart n 0 (hub m) (hub (l+1))) (chart n 0 (hub l) (hub (l+1))) at q
    change chart n 0 (hub m) (hub (l+1))=3+m
    rw [r,t] at q
    rcases h.lt_or_eq with f|rfl
    · omega
    exact r

abbrev top (n : ℕ) := (expand U n).take (endAt n+1)
abbrev flat (n : ℕ) := scores (word (top n))

theorem width (n : ℕ) : (top n).values.length=endAt n+1 := by
  change ((expand U n).values.take _).length = _
  rw [List.length_take,show (expand U n).values.length=12+off n from length n]
  unfold endAt;omega

theorem aligned (l : y≤endAt n) (i x : ℕ) : flat n i x y=chart n i x y :=
  score_agrees (word_agrees (s:=top n) (t:=expand U n) (x:=endAt n+1) (fun j hj => by
    change ((expand U n).values.take _)[j]?=_
    rw [List.getElem?_take_of_lt hj])) (Nat.lt_succ_of_le l) i

#print axioms full
end Twelve
end Shutter
end Twin
end GapStudy.GapNext.Leaf
