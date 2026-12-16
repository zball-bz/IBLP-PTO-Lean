import KPLevels.PhaseKernel
import OneYTruth.BareGap.Comparison

/-! Both the ordinary KP theory and the arbitrary real-clock
recursion theory dominate every finite dimension of the original
thin theories. In particular both strictly exceed the fixed
countable-ordinal clock. -/
namespace GapStudy.Phases
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function Reduct Thin Thin.HeadClock BoundedDef
open HeadClock.NameCode (pack pair pair_inj pair_graph)
open OldInduction (old)
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
attribute [local instance] indexOrder
open GapStudy.Separation
open Thin.HeadClock.NameEval

def placement (H : HeadData V) : RankTransfer.Placement H (Eliminate.relation H) (Reals V) where
  B := HeadBackground.outer H (Equiv.refl _)
  e := Equiv.refl _
  agree _ _ _ := Iff.rfl
  map := Subtype.val
  mem _ _ := Iff.rfl
  nums _ := rfl
  pair x y z q := (HeadBackground.base H).pair_eq ((Image.pair_part H z x y).mp q)
  down z y m := ⟨⟨z,H.closed y.property m⟩,rfl⟩
  source _ h := HeadBackground.represents _ _ h

theorem from_dimension [Nonempty U] (M : KP V) (G : Bare.Ground V)
    {Q : Declared.Order} (h : Original.proves k Q) : Valid V (fun _ => True) (Original.wo Q) := by
  letI := Joint.Old.numbers G.toHeadData
  let B : OldDef.Base := ⟨_,V,G.toHeadData⟩
  obtain ⟨_,_,T,⟨P⟩⟩ := Schedule.promotes k B G.vl G.ac G.hc G.no (placement _)
    (solve M B.H k (Schedule.process k B) (OldDef.Hist.Elementary.step (Schedule.elementary k) B))
  exact (Bare.valid_wo G.toHeadData Q).mpr (transfer (Bare.Reglue.arithmetic _) T P h)

theorem one_strict : OneY.PairPTO.alpha < OmegaY.PTO.omegaType := by
  rw [←Bare.finite_sup.2]
  exact (ciSup_le (fun n => Bare.global_le_G1 (Nat.succ_pos n))).trans_lt Original.G1_lt_omega

#print axioms from_dimension
#print axioms one_strict
end
end GapStudy.Phases

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OneY.PairPTO
namespace Schema

theorem dimension_to_K {k : ℕ} {Q : Declared.Order} (p : Original.proves k Q) :
    Bare.proves KNamed Q := by
  apply (same_wo Q).mpr
  apply (Bare.proof_iff (fun _ e => marked_first e) _).mpr
  intro U _ V m
  obtain ⟨M,_⟩ := marked_models.mp m
  obtain ⟨G,_⟩ := (Bare.plus_models 1).mp (blocks m 0)
  exact Phases.from_dimension M G p

theorem omega_to_K : OmegaY.PTO.omegaType ≤ Bare.pto KNamed := by
  rw [←Original.sup_eq_omega]
  apply ciSup_le
  intro k
  refine csSup_le' ?_
  rintro _ ⟨Q,p,rfl⟩
  exact Bare.otp_le (dimension_to_K p)

theorem fixed_lt_K : Fragments.size ThreeSort.Arithmetic.convention GapNext.Strong.S <
    Bare.pto KNamed := by
  rw [GapNext.Strong.exact_size]
  exact Phases.one_strict.trans_le omega_to_K

theorem fixed_lt_R : Fragments.size ThreeSort.Arithmetic.convention GapNext.Strong.S <
    Fragments.size ThreeSort.Arithmetic.convention RealClock.R := by
  rw [GapNext.Strong.exact_size]
  exact Phases.one_strict.trans_le RealClock.omega_lower

#print axioms dimension_to_K
#print axioms omega_to_K
#print axioms fixed_lt_K
#print axioms fixed_lt_R
end Schema
end
end GapStudy.Separation
