import GapNext.BroadCore

/-! Strict bounds at S₁₀ followed by 16 and all its proper predecessors. This is a strict advance inside the eleventh initial segment. -/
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

namespace Broad
open Latch
namespace Sixteen
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem sole (e : Hazard (cols n) (chart n) z x p) :
    ∃ m, z=5+off m ∧ x=6+off m ∧ p=3+off m := by
  have a := e.left
  have l := e.lt
  obtain ⟨m,g,v⟩ := wide (a.trans_lt l) e.last e.wide
  obtain ⟨t,r⟩ := second_col e.second
  have h : z=5+off m ∧ p=3+off m := by unfold off offset at *;omega
  obtain ⟨rfl,rfl⟩ := h
  have b := (positive (by decide) (by decide) l e.last).mp e.live
  exact ⟨m,rfl,by omega,rfl⟩

theorem family (n : ℕ) : Soft (cols n) (chart n) := by
  refine ⟨core n,?_⟩
  intro z x p e
  obtain ⟨m,rfl,rfl,rfl⟩ := sole e
  refine ⟨by omega,by omega,?_,?_,?_,?_,fun h => by contradiction⟩
  · rw [same_block (by decide) le_rfl (by decide) e.last]
    rfl
  · intro y a b
    rw [local_low (by decide) a (by omega) (b.trans_lt e.last)]
    rfl
  · intro y q v
    exact Nat.eq_zero_of_not_pos fun f => by
      have s : Star (chart n) (cols n) (3+off m) y := ⟨by omega,v,f⟩
      rcases stars s with g|⟨_,_,h⟩ <;> omega
  intro i y a b t v
  exact Nat.eq_zero_of_not_pos fun f => by
    have q : i=4+off m ∨ i=5+off m ∨ i=6+off m := by omega
    rcases q with rfl|rfl|rfl <;>
      rw [positive (by decide) (by decide) (b.trans_lt t) v] at f <;> omega

theorem branches (n : ℕ) : rho (OneY.Star.branch point n)<depth second :=
  Broad.bound (t:=OneY.Star.branch point n) (D:=chart n)
    (shallow.expand n) (fun _ _ _ => rfl) (family n)

theorem capped : rho point ≤ depth second := by
  rw [←(OneY.Star.cofinal point (OneY.Star.grows point (k:=0) (j:=1) (y:=3) bad)).2]
  exact Ordinal.iSup_le_iff.mpr fun n => (branches n).le

theorem positions : rho Ten.ten < rho point ∧ rho point < rho (headAt 11) := by
  refine ⟨(typein_lt_typein GeneratedLt).mpr
    (ZeroY.SeqLt.take_lt (s:=P.values) (n:=10) (by decide)),(typein_lt_typein GeneratedLt).mpr ?_⟩
  apply ZeroY.SeqLt.of_first_difference (s:=P.values) (t:=(headAt 11).val.values)
    (c:=10) (by decide) (by decide) _ (by decide)
  intro i hi
  rw [←List.getElem?_take_of_lt hi,←List.getElem?_take_of_lt (l:=(headAt 11).val.values) hi]
  rfl

theorem strict : rho point < SpineOrder.rank 8 := capped.trans_lt Latch.strict
theorem weak : rho point < Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  strict.trans (Spines.strict 8)

open OmegaY.PTO.Gap
theorem bare : rho point < Thin.Bare.pto (Thin.Bare.Reglue.loose 0) :=
  weak.trans_eq Weak.exact_pto

#print axioms positions
#print axioms weak
#print axioms bare
end Sixteen
end Broad
end Twin
end GapStudy.GapNext.Leaf
