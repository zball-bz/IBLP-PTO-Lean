import Weak.Pin
import Weak.Fan

/-! Conditional calibration. The equality identifying the theory is
always an explicit parameter. These lemmas do not assume that a proposed
iBLP address has the same order type. -/
namespace IBLP.Shift.Weak
open WF030 OneY.Numeric OneY.PairPTO Ordinal

abbrev y := OneY.Star.a
abbrev ys (m : Nat) := OneY.Star.branch y m
abbrev q := Star.Q
abbrev qs (m : Nat) := Star.packets (m+2)

theorem literal : y.val.values=[1,3,4,2,5,8,10,4,9,14,17,10] := rfl

theorem first_y : (ys 0).val.values=[1,3,4,2,5,8,10,4,9,14,17] := by
  rw [ys,OneY.Star.split_a];rfl

theorem exact_y (m : Nat) :
    (ys m).val.values = OneY.Star.U ++ OneY.Star.block OneY.Star.V (m+1) := by
  have aux : ∀ k, OneY.Star.V ++ OneY.Star.block OneY.Star.V k =
      OneY.Star.block OneY.Star.V (k+1) := by
    intro k
    induction k with
    | zero => simp [OneY.Star.block]
    | succ k ih => rw [OneY.Star.block,←List.append_assoc,ih];rfl
  rw [ys,OneY.Star.split_a,List.append_assoc,aux]

theorem y_sup : (⨆ m, rho (ys m))=rho y :=
  (OneY.Star.cofinal _ OneY.Star.inc_a).2

theorem y_part (m : Nat) : rho (ys m)<rho y :=
  (OneY.Star.inc_a (Nat.lt_succ_self m)).trans_le
    (rho_le_of_path _ _ (ExpansionPath.single _ _))

theorem q_part (m : Nat) : R (qs m)<R q := by
  rw [qs,←Star.full]
  exact step_lt (sound030.ofPath Star.path) ⟨by decide,_,rfl⟩

theorem q_sup : (⨆ m, R (qs m))=R q := Star.cofinal.symm

theorem y_cut {w : Ordinal.{0}} (reported : w=rho y) (s : GeneratedExpr) :
    (rho s<w ↔ GeneratedLt s y) ∧
    (rho s<w ↔ ∃ m, rho s<rho (ys m)) ∧
    (rho OneY.Star.neighbor ≤ rho s ∧ rho s < w ↔
          OneY.Star.earlier.values <+: s.val.values) := by
  rw [reported]
  exact ⟨typein_lt_typein GeneratedLt,
    (OneY.Star.cofinal _ OneY.Star.inc_a).1 _,OneY.Star.cut s⟩

theorem candidate_iff {w : Ordinal.{0}} (reported : w=rho y) :
    R q=w ↔ (∀ m, ∃ j, R (qs m)<rho (ys j)) ∧ (∀ j, ∃ m, rho (ys j)<R (qs m)) := by
  rw [reported]
  constructor
  · intro e
    refine ⟨fun m => ?_,fun j => ?_⟩
    · apply Ordinal.lt_iSup_iff.mp
      rw [y_sup,←e]
      exact q_part _
    apply Ordinal.lt_iSup_iff.mp
    rw [q_sup,e]
    exact y_part _
  rintro ⟨left,right⟩
  apply le_antisymm
  · rw [←q_sup]
    exact Ordinal.iSup_le_iff.mpr (fun m => by
      obtain ⟨j,h⟩ := left m;exact h.le.trans (y_part j).le)
  rw [←y_sup]
  exact Ordinal.iSup_le_iff.mpr (fun j => by
    obtain ⟨m,h⟩ := right j;exact h.le.trans (q_part m).le)

theorem test_cases {w : Ordinal.{0}} (reported : w=rho y) :
    (R q<w ↔ ∃ j, R q < rho (ys j)) ∧
    (w<R q ↔ ∃ m, w < R (qs m)) := by
  refine ⟨?_,?_⟩
  · rw [reported,←y_sup,Ordinal.lt_iSup_iff]
  rw [←q_sup,Ordinal.lt_iSup_iff]

theorem limit_test {w : Ordinal.{0}} (below : Diagram → Prop)
    (spec : ∀ X, below X ↔ R X<w) :
    R q=w ↔ ¬below q ∧ ∀ m, below (qs m) := by
  simp only [spec,not_lt]
  constructor
  · rintro rfl
    exact ⟨le_rfl,q_part⟩
  rintro ⟨a,h⟩
  refine le_antisymm ?_ a
  rw [←q_sup]
  exact Ordinal.iSup_le_iff.mpr fun i => (h i).le

theorem between {w : Ordinal.{0}} (reported : w=rho OneY.Star.a) :
    rho OneY.Star.b < w ∧ w<rho OneY.Star.c ∧
      w<OneY.Weak.price OneY.Weak.access ∧
      OneY.Weak.price OneY.Weak.access < SingleTop.rank (s:=2) (by decide) 3 := by
  rw [reported]
  exact ⟨OneY.Star.positions.2.1,OneY.Weak.new_bound.1,
    lt_of_lt_of_le (lt_trans OneY.Weak.new_bound.1 OneY.Weak.below_fan) OneY.Weak.rho_le,
    OneY.Weak.top_cut⟩

#print axioms exact_y
#print axioms y_cut
#print axioms candidate_iff
#print axioms test_cases
#print axioms limit_test
#print axioms between
end IBLP.Shift.Weak
