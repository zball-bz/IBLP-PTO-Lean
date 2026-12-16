import JointNext.Window
import Recode.Equivalence
import IBLPHistory.Lower
import Capacity.Bound

/-! The first calibration and the interval for W are independent of
which of the two conventions on presentations is used. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic ThreeSort.Inner Fragments
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap GapNext.Weak IBLP IBLP.Shift IBLP.WF030

theorem primitive_base : size prim₂ Z2 = size rec₂ Z2 :=
  zero_ordinals.2.symm.trans ((Recode.level 0).trans zero_ordinals.1)

theorem primitive_weak : size Primitive.reading W = size convention W :=
  Recode.equivalent Set.subset_union_left

theorem primitive_one : R (fromLimit 0 [1]) = size prim₂ Z2 := one_z2.trans primitive_base.symm

theorem primitive_gap : size Primitive.reading W = Thin.Bare.pto RealGap.tw :=
  primitive_weak.trans height_pto

theorem primitive_window :
    R (fromLimit 0 [1]) = size prim₂ Z2 ∧
    size prim₂ Z2 < size Primitive.reading W ∧
    size Primitive.reading W ≤ rho (seedWord 3) ∧
    rho (seedWord 3) ≤ R (fromLimit 0 [2,2]) ∧
    R (fromLimit 0 [2,2]) < R IBLP.B := by
  rw [primitive_weak,primitive_base]
  exact ⟨one_z2,weak_ordinals.1,weak_ordinals.2.2,YNext.two_thin.2.2.1,
    YNext.two_thin.2.2.2.2⟩

theorem primitive_omitted : ∃ p : Primitive.Presented,
    proven Primitive.reading W p ∧ ¬proven prim₂ Z2 p ∧
    R (fromLimit 0 [1]) < p.otp ∧ p.otp < rho (seedWord 3) := by
  obtain ⟨q,d,_,l,_⟩ := omitted
  obtain ⟨p,m,b⟩ := Recode.strict (Γ:=W) Set.subset_union_left d
  have g : R (fromLimit 0 [1]) < p.otp := l.trans b
  exact ⟨p,m,fun t => g.not_ge ((instance_le _ t).trans_eq primitive_one.symm),g,
    p.same_type.symm.trans_lt (weak_instance (q:=p.declared) m).1⟩

theorem zero_strict {p : Primitive.Presented} (v : proven prim₂ Z2 p) :
    p.otp < R (fromLimit 0 [1]) := by
  rw [one_zero]
  exact p.same_type.symm.trans_lt (Recode.separate (Γ:=Tagged.T 0) (q:=p.declared)
    (Set.Subset.refl _) ((prim_program _).mpr v))

theorem both_upper {j : ℕ} (b : Fragments.B Primitive.reading (Tagged.T (j+1)) (point j)) :
    Fragments.B convention (Tagged.T (j+1)) (point j) := by
  intro q h
  obtain ⟨p,t,m⟩ := Recode.strict (Γ:=Tagged.T (j+1)) (q:=q) (Tagged.mono (Nat.zero_le _)) h
  exact m.trans (b p t)

theorem level_if {j : ℕ} (l : History.Reads (j+1) (point j))
    (u : ∀ q : Primitive.Presented, R (point j) ≤ q.otp →
      Nonempty (Refutation.Realization j (R (point j)) q)) :
    size Primitive.reading (Tagged.T (j+1)) = R (point j) ∧
    size convention (Tagged.T (j+1)) = R (point j) := by
  have t := History.exact_if l (Refutation.upper u)
  exact ⟨t,(Recode.level _).symm.trans t⟩

#print axioms primitive_one
#print axioms primitive_gap
#print axioms primitive_window
#print axioms primitive_omitted
#print axioms zero_strict
#print axioms level_if
end GapStudy.Joint
