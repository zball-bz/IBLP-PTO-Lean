import GapNext.TwinSeven

/-! A strict bound for the seven-letter native 1-Y expression. The local rank argument requires neither a uniform WO assertion over widths nor a common bound on gap histories. -/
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

theorem branches (n : ℕ) : rho (OneY.Star.branch OneY.Star.b n)<depth anchor :=
  shape_bound (t:=OneY.Star.branch OneY.Star.b n) (D:=chart n)
    (shallow.expand n) (fun _ _ _ => rfl) (shape n)

theorem cap : rho OneY.Star.b≤depth anchor := by
  rw [←(OneY.Star.cofinal OneY.Star.b
    (OneY.Star.grows OneY.Star.b (k:=0) (j:=1) (y:=3) bad)).2]
  exact Ordinal.iSup_le_iff.mpr fun n => (branches n).le

theorem seven_strict : rho Fan.Six.word6 < rho OneY.Star.b ∧ rho OneY.Star.b<SpineOrder.rank 7 :=
  ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=B.values) (n:=6) (by decide)),
    cap.trans_lt ((Dynamic.depth_lt (Dynamic.initial_lt 1 3 (by decide) (by decide : 3<5))).trans
      Leaf.strict)⟩

theorem weak : rho OneY.Star.b < Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  seven_strict.2.trans (Spines.strict 7)

open OmegaY.PTO.Gap
theorem bare : rho OneY.Star.b < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  weak.trans_eq Weak.exact_pto

#print axioms seven_strict
#print axioms weak
#print axioms bare
end Seven
end Twin
end GapStudy.GapNext.Leaf
