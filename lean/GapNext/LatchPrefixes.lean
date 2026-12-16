import GapNext.LatchResult

/-! The three intermediate prefixes are native generated expressions. Each strict comparison is a proper-prefix comparison in the upstream order. -/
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

open OneY OneY.Numeric Native

def headAt (n : ℕ) : GeneratedExpr :=
  ⟨_,3,OneY.Star.A_path.trans (path_take OneY.Star.A n)⟩

theorem prefix_lt (l : m<n) (v : n≤12) : rho (headAt m) < rho (headAt n) := by
  apply (typein_lt_typein GeneratedLt).mpr
  have p : m<(OneY.Star.A.values.take n).length := by
    rw [List.length_take]
    have : OneY.Star.A.values.length=12 := rfl
    omega
  have w := ZeroY.SeqLt.take_lt p
  rw [List.take_take,Nat.min_eq_left l.le] at w
  exact w

theorem chain :
    rho OneY.Star.b < rho (headAt 8) ∧
    rho (headAt 8) < rho (headAt 9) ∧
    rho (headAt 9) < rho Ten.ten ∧
    rho Ten.ten < rho (headAt 11) ∧
    rho (headAt 11) < rho OneY.Star.a :=
  ⟨prefix_lt (by decide : 7<8) (by decide),prefix_lt (by decide : 8<9) (by decide),
    prefix_lt (by decide : 9<10) (by decide),prefix_lt (by decide : 10<11) (by decide),
    prefix_lt (by decide : 11<12) (by decide)⟩

theorem to_ten (l : n≤10) :
    rho (headAt n) < Fragments.size ThreeSort.Arithmetic.convention Weak.W := by
  rcases l.lt_or_eq with t|rfl
  · exact (prefix_lt t (by decide)).trans Ten.weak
  exact Ten.weak

#print axioms chain
#print axioms to_ten
end Latch
end Twin
end GapStudy.GapNext.Leaf
