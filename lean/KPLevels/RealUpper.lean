import KPLevels.HistoryRead

/-! Same-program upper bound for low recursion on arbitrary
existing real-subdomain well-orders. The ambient family sort is
the class of all existing subsets of the internal real set. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OneY.PairPTO
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic

namespace Scene
variable [Nonempty U] (B : Scene V)

theorem scheme : RealClock.Scheme B.ground := by
  intro I E k p ρ
  obtain ⟨r,t,f,v,e,j⟩ := B.ranked_clock I E k
  obtain ⟨g,q⟩ := (B.kernel I.val r ρ p).solve B.kp e j
  obtain ⟨F,h⟩ := B.table I g
  refine ⟨F,?_⟩
  intro i m
  obtain ⟨G,s,l⟩ := B.prior_table I E F i g v h
  refine ⟨G,s,fun x => ?_⟩
  have b : B.ground.edge F i x ↔ Graph.Entry V g i.val x.val := by
    refine (h _).trans ?_
    constructor
    · rintro ⟨y,_,z,u,t⟩
      obtain ⟨rfl,rfl⟩ := B.ground.pair_eq (u.symm)
      exact t
    exact fun t => ⟨_,m,_,rfl,t⟩
  exact b.trans ((q _ m _ x.property).trans (B.current ρ p i x G _ _ _ l))

theorem holds {q : Declared.Order} (h : derives RealClock.R q) : Bare.Holds B.H q := by
  obtain ⟨m,n⟩ := (RealClock.real_wo q).mp h B.model B.ground B.scheme
  have s := (min_iff B.numeric q).mp n
  rw [B.all_reals] at s
  exact ⟨m,s⟩

end Scene

namespace Schema
variable {Q : Declared.Order}

theorem real_to_ranked (h : derives RealClock.R Q) : Bare.proves RankedL Q := by
  apply (Bare.proof_iff (fun _ m => ranked_pure m) Q).mpr
  intro U _ V t
  obtain ⟨B⟩ := scene t
  exact (Bare.valid_wo _ _).mpr (B.holds h)

theorem real_to_delta (h : derives RealClock.R Q) : Bare.proves DeltaK Q :=
  ranked_to_delta (real_to_ranked h)

theorem real_to_sigma (h : derives RealClock.R Q) : Bare.proves SigmaK Q :=
  delta_to_sigma (real_to_delta h)

theorem real_upper : Fragments.size convention RealClock.R ≤ Bare.pto DeltaK :=
  Fragments.upper convention fun _ h => Bare.otp_le (real_to_delta h)

#print axioms Scene.scheme
#print axioms real_to_ranked
#print axioms real_to_delta
#print axioms real_upper
end Schema
end
end GapStudy.Separation
