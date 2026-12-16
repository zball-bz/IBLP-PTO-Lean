import GapNext.DormantFive

/-! A strict comparison at the five-letter prefix of the target twelve-letter word. -/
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

open OmegaY.PTO.Gap
theorem all_five (n : ℕ) : rho (OneY.Star.branch word5 n) ≤ unit * depth a₃ :=
  bound (t:=OneY.Star.branch word5 n) (D:=sheet n)
    (shallow5.expand n) (fun _ _ _ => rfl) (sleeping5 n)

theorem five_cap : rho word5 ≤ unit * depth a₃ := by
  rw [←(OneY.Star.cofinal word5 (OneY.Star.grows word5 (k:=1) (j:=0) (y:=3) bad5)).2]
  exact Ordinal.iSup_le_iff.mpr all_five

theorem five_strict : rho NativeY.word3 < rho word5 ∧ rho word5 < SpineOrder.rank 10 :=
  ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=five.values) (n:=3) (by decide)),five_cap.trans_lt budget⟩

theorem weak : rho word5 < Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  five_strict.2.trans (Spines.strict 10)

theorem bare : rho word5 < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  weak.trans_eq Weak.exact_pto

#print axioms five_strict
#print axioms weak
#print axioms bare
end Dormant
end GapStudy.GapNext.Leaf

