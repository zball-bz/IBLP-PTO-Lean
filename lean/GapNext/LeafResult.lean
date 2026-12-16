import GapNext.LeafNative

/-! A direct strict lower bound for weak Π²₀ recursion and for the open
second real gap, strictly improving the integer (1,3) comparison. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace NativeY
open OneY OneY.Numeric Native Native.Blocks
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem all_branches (n : ℕ) : rho (OneY.Star.branch word3 n) ≤ Dynamic.depth bound :=
  diagram_bound (t:=OneY.Star.branch word3 n) (D:=table n)
    (shallow3.expand n) (fun _ _ _ => rfl) (diagram3 n)

theorem below : rho word3 ≤ Dynamic.depth bound := by
  have h := (OneY.Star.cofinal word3 (OneY.Star.grows word3 (k:=0) (j:=0) (y:=1) bad3)).2
  rw [←h]
  exact Ordinal.iSup_le_iff.mpr all_branches

theorem strict_three : seedRank 2 < rho word3 ∧ rho word3 < SpineOrder.rank 7 :=
  ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=three.values) (n:=2) (by decide)),below.trans_lt strict⟩

theorem weak : rho word3 < Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  strict_three.2.trans (Spines.strict 7)

open OmegaY.PTO.Gap
theorem bare : rho word3 < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  weak.trans_eq Weak.exact_pto

#print axioms strict_three
#print axioms weak
#print axioms bare
end NativeY
end GapStudy.GapNext.Leaf

