import JointNext.Conventions
import GapNext.DynamicClosure

/-! A strict calibration of native TBMS relative to the three
theories, without identifying it with any particular 1-Y word. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic ThreeSort.Inner Fragments Ordinal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap GapNext IBLP IBLP.Shift IBLP.WF030
open OneY.PairPTO.Window.Relax

theorem tbms_position :
    size prim₂ Z2 < type TBMS.PTO.Before ∧
    type TBMS.PTO.Before < SpineOrder.rank 7 ∧
    SpineOrder.rank 7 < size Primitive.reading GapNext.Weak.W ∧
    size Primitive.reading GapNext.Weak.W ≤ rho (seedWord 3) ∧
    rho (seedWord 3) ≤ R (fromLimit 0 [2,2]) := by
  have d : size prim₂ Z2 = seedRank 2 := primitive_one.symm.trans YNext.address.1
  exact ⟨d.trans_lt TBMS.PTO.strict_bounds.1,Dynamic.first_cap,
    (Spines.strict 7).trans_eq primitive_weak.symm,primitive_window.2.2.1,YNext.two_thin.2.2.1⟩

theorem above_matrix :
    ∃ p : Primitive.Presented, proven Primitive.reading GapNext.Weak.W p ∧
      ¬proven prim₂ Z2 p ∧ type TBMS.PTO.Before < p.otp ∧ p.otp < rho (seedWord 3) := by
  obtain ⟨q,d,b⟩ := Spines.witness 7
  obtain ⟨p,h,t⟩ := Recode.strict (Γ:=GapNext.Weak.W) Set.subset_union_left d
  have l := (Dynamic.first_cap.trans b).trans t
  exact ⟨p,h,fun e => (tbms_position.1.trans l).not_ge (instance_le _ e),l,
    p.same_type.symm.trans_lt (weak_instance (q:=p.declared) h).1⟩

theorem locate {β : Ordinal.{0}} (l : size prim₂ Z2 < β) (h : β ≤ R (fromLimit 0 [2,2])) :
    ∃! T, Path IBLP.D T ∧ R T=β ∧ fromLimit 0 [1] <+: T ∧ 4<T.length := by
  obtain ⟨Y,p,_,e⟩ := strict_path Path.belowB (h.trans_lt YNext.two_thin.2.2.2.2)
  have a := (primitive_one.trans_lt l).trans_eq e.symm
  rw [Weak.small_cases.1] at a ⊢
  rw [Weak.Window.concrete.1] at h
  have u := TR.order_path (Bands.std 1) p (e.trans_le h)
  have j := TR.force_prefix (Bands.std 0) u (Bands.earlier 0) a.le
  have v : (Bands.X 0).length < Y.length := Nat.lt_of_not_ge fun k =>
    a.ne (congrArg IBLP.Shift.R (j.eq_of_length_le k))
  change 4 < Y.length at v
  exact ⟨Y,⟨p,e,j,v⟩,fun T d => TR.same_rank d.1 p (d.2.1.trans e.symm)⟩

theorem tbms_address :
    (∃! T, Path IBLP.D T ∧ R T=type TBMS.PTO.Before ∧ fromLimit 0 [1] <+: T ∧ 4<T.length) ∧
    (∃ t : OneY.Numeric.GeneratedExpr, rho t=type TBMS.PTO.Before ∧
      ∃ x w, t.val.values=1::3::x::w) := by
  have d := tbms_position
  have b := (d.2.1.trans d.2.2.1).trans_le d.2.2.2.1
  obtain ⟨t,e,_⟩ := below_rho b
  exact ⟨locate d.1 (b.le.trans d.2.2.2.2),t,e,
    PowerView.first_two (r:=0) (TBMS.PTO.strict_bounds.1.trans_eq e.symm) (e.trans_lt b)⟩

theorem weak_address :
    ∃! T, Path IBLP.D T ∧ R T=size Primitive.reading GapNext.Weak.W ∧
      fromLimit 0 [1] <+: T ∧ 4<T.length :=
  locate primitive_window.2.1 (primitive_window.2.2.1.trans YNext.two_thin.2.2.1)

#print axioms tbms_position
#print axioms above_matrix
#print axioms tbms_address
#print axioms weak_address
end GapStudy.Joint
