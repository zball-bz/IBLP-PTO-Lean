import Weak.Window
import GapBridge.YLadder

/-! Explicitly test the nearest numerical guess for the first successor.
Only the two geometric bounds and the lower estimate on the theory
remain assumptions. The 1-Y comparison itself is unconditional. -/
namespace IBLP.Shift.Weak.Successor
open OneY.Numeric OneY.PairPTO IBLP.Shift.Bands Ordinal
def eleven : ZeroY.Expr := ⟨[1,3,4,2,5,8,10,4,9,14,17,11],by simp [ZeroY.Legal]⟩
def nextY : GeneratedExpr :=
  ⟨eleven,3,OneY.Star.ceiling_path.trans
    (OneY.YCertificate.lower _ _ rfl rfl (by decide) (by decide))⟩

theorem follows : rho y < rho nextY := by
  apply (typein_lt_typein GeneratedLt).mpr
  apply ZeroY.SeqLt.of_first_difference (s:=OneY.Star.A.values) (t:=eleven.values)
    (c:=11) (by decide) (by decide) _ (by decide)
  intro i h
  rw [←List.getElem?_take_of_lt h,← List.getElem?_take_of_lt (l:=eleven.values) h]
  rfl

theorem first_three (t : GeneratedExpr) (h : [1,3,4] <+: t.val.values) :
    rho t < rho OneY.Weak.Twin.smaller := by
  apply (typein_lt_typein GeneratedLt).mpr
  change ZeroY.SeqLt t.val.values OneY.Star.w_1_3_5.values
  obtain ⟨u,e⟩ := h
  rw [←e]
  apply ZeroY.SeqLt.of_first_difference (c:=2) (by simp) (by decide) _ _
  · intro i l
    rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> rfl
  exact Nat.lt_succ_self 4

theorem compare_next :
    rho y<rho nextY ∧ rho nextY<rho OneY.Weak.Twin.smaller :=
  ⟨follows, first_three nextY (List.prefix_iff_eq_take.mpr rfl)⟩

theorem three_out {e : Ordinal.{0}}
    (physical : OneY.Weak.price OneY.Weak.Twin.ok ≤ R thin)
    (floorBound : R (X 1) ≤ e)
    (t : GeneratedExpr) (h : [1,3,4] <+: t.val.values) : rho t<e :=
  ((first_three t h).trans_le (OneY.Weak.Twin.bound.trans physical)).trans_le
    ((compare.2.1.trans Window.ceiling_lt).le.trans floorBound)

theorem first_two (t : GeneratedExpr) (h : [1,3] <+: t.val.values) :
    rho t < seedRank 3 := by
  apply (typein_lt_typein GeneratedLt).mpr
  change ZeroY.SeqLt t.val.values [1,4]
  obtain ⟨u,e⟩ := h
  rw [←e]
  apply ZeroY.SeqLt.of_first_difference (c:=1) (by simp) (by decide) _ _
  · intro i l
    rw [show i=0 by omega];rfl
  exact Nat.lt_succ_self 3

theorem two_out {e : Ordinal.{0}} (geometric : seedRank 3 ≤ R (X 1))
    (floorBound : R (X 1) ≤ e)
    (t : GeneratedExpr) (h : [1,3] <+: t.val.values) : rho t<e :=
  (first_two t h).trans_le (geometric.trans floorBound)

theorem all_out {n : ℕ} {e : Ordinal.{0}}
    (geometric : seedRank (3+n) ≤ R (X (n+1)))
    (floorBound : R (X (n+1)) ≤ e) : rho (OneY.Pascal.proposal n)<e :=
  ((OneY.Pascal.window n).2.2.1.trans (OneY.Pascal.window n).2.2.2).trans_le
    (geometric.trans floorBound)

#print axioms compare_next
#print axioms first_three
#print axioms three_out
#print axioms two_out
#print axioms all_out
end IBLP.Shift.Weak.Successor
