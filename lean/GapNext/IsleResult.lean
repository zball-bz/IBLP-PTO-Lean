import GapNext.IsleRange

/-! The word ending in sixteen and five is strictly above the word ending in sixteen and strictly below weak recursion. -/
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

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}
namespace Five
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
open Latch (headAt)
theorem branches (n : ℕ) : rho (OneY.Star.branch point n)<depth first :=
  Isle.rank (t:=OneY.Star.branch point n) (D:=chart n)
    (shallow.expand n) (fun _ _ _ => rfl) (family n)

theorem capped : rho point ≤ depth first := by
  rw [←(OneY.Star.cofinal point (OneY.Star.grows point (k:=0) (j:=0) (y:=7) bad)).2]
  exact Ordinal.iSup_le_iff.mpr fun n => (branches n).le

theorem positions :
    rho Broad.Sixteen.point < rho point ∧ rho point < rho Broad.Obstruction.witness := by
  refine ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=P.values) (n:=11) (by decide)),(typein_lt_typein GeneratedLt).mpr ?_⟩
  apply ZeroY.SeqLt.of_first_difference (s:=P.values) (t:=Broad.Obstruction.R.values)
    (c:=11) (by decide) (by decide) _ (by decide)
  intro i hi
  rw [←List.getElem?_take_of_lt hi,←List.getElem?_take_of_lt (l:=Broad.Obstruction.R.values) hi]
  rfl

theorem strict : rho point < SpineOrder.rank 8 :=
  capped.trans_lt ((Dynamic.depth_lt (Dynamic.initial_lt _ _ (by decide) _)).trans Latch.strict)

theorem weak : rho point < Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  strict.trans (Spines.strict 8)

open OmegaY.PTO.Gap
theorem bare : rho point < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  weak.trans_eq Weak.exact_pto

theorem window :
    rho Broad.Sixteen.point<rho point ∧ rho point < rho (headAt 11) ∧
    rho point < Fragments.size ThreeSort.Arithmetic.convention Weak.W ∧
    Fragments.size ThreeSort.Arithmetic.convention Weak.W < rho (seedWord 3) :=
  ⟨positions.1,positions.2.trans Broad.Obstruction.located.2,weak,Ceiling.weak_strict⟩

#print axioms window
#print axioms strict
#print axioms bare
end Five
end Isle
end Twin
end GapStudy.GapNext.Leaf
