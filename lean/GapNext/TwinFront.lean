import GapNext.TwinNative

/-! An exact reading of all contacts from the first three columns and of all possible upper stars in the repeated blocks. -/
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

theorem front (l : x<3) (f : x<y) (v : y<cols n) :
    (chart n 1 x y=if x=0 ∧ y=1 then 1 else 0) ∧
    (chart n 0 x y=if x=0 ∨ y<3 then 1 else 0) := by
  obtain ⟨z,h,r,a,b,q⟩ := initial (i:=1) l f.le v
  obtain ⟨w,t,s,d,g,e⟩ := initial (i:=0) l f.le v
  rw [q,e]
  rcases lt_or_ge y 3 with p|p
  · rw [a p,d p]
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;>
      rcases (show y=1 ∨ y=2 by omega) with rfl|rfl <;> first | omega | exact ⟨rfl,rfl⟩
  rw [if_neg (by omega)]
  simp only [show ¬y<3 by omega,or_false]
  all_goals
    rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with rfl|rfl|rfl
    all_goals constructor
    all_goals first
    | rcases (show z=3 ∨ z=4 ∨ z=5 by omega) with rfl|rfl|rfl <;> rfl
    | rcases (show w=3 ∨ w=4 ∨ w=5 by omega) with rfl|rfl|rfl <;> rfl

theorem classify (s : Star (chart n) (cols n) x y) :
    (x=0 ∧ y=1) ∨ ∃ m, x=3+off m ∧ (y=4+off m ∨ y=5+off m) := by
  rcases lt_or_ge x 3 with p|p
  · left
    by_contra g
    exact s.hit.ne' ((front p s.lt s.last).1.trans (if_neg g))
  have f := s.lt
  have w := s.hit
  rw [read s.last] at w
  obtain ⟨m,z,q,r,rfl⟩ := decompose (by omega : 3≤y)
  have l : 3+off m≤x := le_of_not_gt (fun t => w.ne' (early p t q r))
  right
  refine ⟨m,?_,?_⟩
  · by_contra t
    have x4 : x=4+off m := by omega
    rw [x4,show z=5 by omega,within bad 1 m (by decide) (by decide) (by decide),
      raised_above _ (by decide)] at w
    exact lt_irrefl 0 w
  omega

theorem diag_front (w : x≤1) (v : x<cols n) :
    chart n 0 x x=if x=0 then 1 else 2 := by
  rw [read v,Blocks.first bad _ le_rfl (by omega)]
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> rfl

#print axioms classify
end Seven
end Twin
end GapStudy.GapNext.Leaf
