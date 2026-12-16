import GapNext.StepView

/-! Interpret the full weak countable-order recursion scheme in every
two-block height model. WO assertions pass through with the very same
domain and relation program, not merely in the ordinal supremum. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.BoundedDef GapStudy.Joint
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {d f g a b x y : U}
    {i' j' : X → Num V} {x' y' : X → RealSort V} {g' : X → U}
    {I E : RealSort V} {r : ThreeSort.Env (view H)} {i j : Num V}
open OmegaY.PTO.Gap.Thin.Bare GapStudy.RealGap

theorem realizes (N : Ground V) (l : Layers N.toHeadData)
    (w : AllReals V d) (B : Local.Ground (view N.toHeadData)) : Scheme B := by
  intro I E k p σ
  have old := old_reals N l I.val I.property
  obtain ⟨g,e⟩ := recursion N l old (relation_small B w E) (transitive B k) (minima B k)
    (small B w I E p σ) (depends B w I E p σ)
  obtain ⟨F,h⟩ := table_exists B w I g
  refine ⟨F,fun i m => ⟨_,restrict B w I E g F h i,?_⟩⟩
  intro x
  exact (correct B I g F h i m x).trans ((e _ m x.val ((w _).mpr x.property)).trans
    (perform_iff B w I E p σ i x g))

theorem models (N : Ground V) (l : Layers N.toHeadData) :
    ∃ B : Local.Ground (view N.toHeadData), Scheme B := by
  let H := N.toHeadData
  obtain ⟨d,s⟩ := old_real_set H
  have w := (old_real_iff H s).mp (old_reals N l)
  obtain ⟨B⟩ := Local.ground (numeric H) (zero_iff.mpr (low H w))
  exact ⟨B,realizes N l w B⟩

theorem to_cut (Q : Declared.Order) (h : derives W Q) : Bare.proves RealGap.cut Q := by
  apply (Bare.proof_iff (fun _ e => pure_cut e) Q).mpr
  intro U _ V r
  obtain ⟨N,l⟩ := models_cut.mp r
  obtain ⟨B,s⟩ := models N l
  have v := (Arithmetic.WO_iff (numeric N.toHeadData) Q).mpr ((weak_wo Q).mp h _ B s)
  rw [Joint.reals] at v
  exact (Bare.valid_translation N.toHeadData _).mpr v

theorem to_open (Q : Declared.Order) (h : derives W Q) :
    Bare.proves (Reglue.loose 0) Q := (RealGap.same_wo Q).mp (to_cut Q h)

theorem to_height (Q : Declared.Order) (h : derives W Q) :
    Bare.proves RealGap.tw Q := (GapNext.same_program Q).mpr (to_open Q h)

theorem upper : Fragments.size Arithmetic.convention W ≤ Bare.pto (Reglue.loose 0) :=
  Fragments.upper _ (fun Q h => Bare.otp_le (to_open Q h))

theorem upper_height : Fragments.size Arithmetic.convention W ≤ Bare.pto RealGap.tw :=
  upper.trans_eq GapNext.same_pto.symm

#print axioms realizes
#print axioms models
#print axioms to_cut
#print axioms to_open
#print axioms upper_height
end GapStudy.GapNext.Weak

