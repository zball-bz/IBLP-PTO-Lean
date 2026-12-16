import GapNext.ShutterLast

/-! Each five-column unit raises the height of its hub by one while keeping its terminal second-row contact unchanged. -/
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

abbrev hub (m : ℕ) := 7+off m
abbrev left (m : ℕ) := 8+off m
abbrev last (m : ℕ) := 9+off m
abbrev endAt (m : ℕ) := 10+off m

theorem high (h : m≤n) (p : 7≤x) (l : x≤y) (v : y<12) :
    chart n 1 (x+off m) (y+off m)=scores (word U) 1 x y := by
  have e : y+off m<cols n := by rw [length];unfold off offset;omega
  rw [read e,within bad 1 m p l v,raised_above _ le_rfl]

theorem short (h : m≤n) (p : 7≤x) (l : x≤y) (v : y<12) (e : scores (word U) 0 x y<3) :
    chart n 0 (x+off m) (y+off m)=scores (word U) 0 x y := by
  have g : y+off m<cols n := by rw [length];unfold off offset;omega
  rw [read g,within bad 0 m p l v,raised,if_neg]
  exact fun t => e.not_ge t.2

theorem level (h : m≤n) : chart n 0 (hub m) (hub m)=3+m := by
  have l : hub m<cols n := by rw [length];unfold hub off offset;omega
  rw [read l,within bad 0 m le_rfl le_rfl (by decide),
    raised_cut _ (by decide : 0<1)]
  change 3+m*(4-3)=3+m
  rw [show 4-3=1 by rfl,Nat.mul_one]

theorem endpoint (h : m≤n) : chart n 0 (endAt m) (endAt m)=3 := by
  have l : endAt m<cols n := by rw [length];unfold endAt off offset;omega
  rw [read l,within bad 0 m (by decide) le_rfl (by decide),raised,if_neg]
  · rfl
  exact fun t => absurd (show 3≤2 from t.1.2.2) (by decide)

theorem own (h : m≤n) : chart n 0 (hub m) (endAt m)=2 :=
  short h le_rfl (by decide) (by decide) (show 2<3 by decide)

theorem lone (h : m≤n) (l : hub m<x) (r : x<endAt m) : chart n 0 x (endAt m)=1 := by
  unfold hub endAt at *
  rcases (show x=8+off m ∨ x=9+off m by omega) with rfl|rfl
  · exact short h (by decide) (by decide) (by decide) (show 1<3 by decide)
  exact short h (by decide) (by decide) (by decide) (show 1<3 by decide)

theorem pair (h : m≤n) (v : last m<x) : Pair x (chart n) (hub m) (left m) (last m) := by
  unfold hub left last at *
  refine ⟨⟨by omega,by omega,?_⟩,⟨by omega,v,?_⟩,by omega,?_⟩
  · rw [high h le_rfl (by decide) (by decide)]
    exact (show 0<1 by decide)
  · rw [high h le_rfl (by decide) (by decide)]
    exact (show 0<1 by decide)
  rw [short (x:=8) (y:=9) h (by decide) (by decide) (by decide) (show 1<3 by decide)]
  exact (show 0<1 by decide)

#print axioms level
end Twelve
end Shutter
end Twin
end GapStudy.GapNext.Leaf
