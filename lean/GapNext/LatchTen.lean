import GapNext.LatchBound

/-! The first ten entries of the twelve-letter expression have just one exceptional endpoint and a terminal pair of upper children. -/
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

namespace Latch

namespace Ten
open OneY OneY.Numeric Native
set_option maxRecDepth 9000
set_option maxHeartbeats 8000000

def expr : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14],by simp [ZeroY.Legal]⟩
def ten : GeneratedExpr := ⟨expr,3,OneY.Star.A_path.trans (path_take OneY.Star.A 10)⟩
theorem shallow : Shallow 2 expr :=
  NativeY.shallow (OneY.Star.A_path.trans (path_take OneY.Star.A 10))
    (fun e => absurd (congrArg (fun t => t.values.length) e) (by decide))

def low (x y : ℕ) :=
  if x=0 then 1 else if x=1 then if y=1 then 2 else if y=2 then 1 else 0 else
  if x=2 then if y=2 then 2 else 0 else if x=3 then 2 else
  if x≤6 then if y=x then 3 else if y≤6 then 1 else 0 else
  if x=7 then 3 else if x=y then 4 else 1

def high (x y : ℕ) := if x=0 ∧ y=1 ∨ x=3 ∧ 4≤y ∧ y≤5 ∨ x=7 ∧ 8≤y then 1 else 0

abbrev board := scores (word expr)

theorem low_read (q : x≤y) (v : y<10) : board 0 x y=low x y := by
  have : x<10 := by omega
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | omega

theorem high_read (q : x<y) (v : y<10) : board 1 x y=high x y := by
  have : x<10 := by omega
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | omega

#print axioms high_read
end Ten
end Latch
end Twin
end GapStudy.GapNext.Leaf
