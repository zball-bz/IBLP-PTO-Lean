import GapNext.JOpen

/-! Every fixed strict-root table is strictly below the weak recursion ordinal.
Arithmetic truth is eliminated before making the comparison. -/
namespace GapStudy.GapNext.Spines
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Bare.Endpoint Bare.Endpoint.OpenBand
open Function Formula InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}


open GapStudy.ThreeSort GapStudy.Fragments

theorem witness (m : ℕ) : ∃ Q : Declared.Order, Arithmetic.derives Weak.W Q ∧
    SpineOrder.rank m < Q.otp := by
  obtain ⟨T,_,p,l⟩ := larger_in (Γ:=loose 0) (fun _ v => .inl v) (fun _ h => loose_pure h)
    (SpineOrder.no_search m) (tree m)
  exact ⟨_,Weak.from_open _ p,((SpineOrder.strict m).trans l).trans_le (Declared.full_le T)⟩

theorem strict (m : ℕ) :
    SpineOrder.rank m < Fragments.size Arithmetic.convention Weak.W := by
  obtain ⟨Q,p,h⟩ := witness m
  exact h.trans_le (instance_le _ p)

theorem lower :
    (⨆ m, SpineOrder.rank m) ≤ Fragments.size Arithmetic.convention Weak.W :=
  Ordinal.iSup_le_iff.mpr fun m => (strict m).le

theorem open_lower : (⨆ m, SpineOrder.rank m) ≤ Bare.pto (loose 0) :=
  lower.trans_eq Weak.exact_pto

#print axioms witness
#print axioms lower
#print axioms open_lower
end GapStudy.GapNext.Spines

