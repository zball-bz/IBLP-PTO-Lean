import KPLevels.Index

/-! In KP, the supplied V=L axiom for actual history tests gives
the required uniform Σ₁ graph, with no higher-level closure
assumption. A single history containing an ordinal has enough
rows to supply the stage at that ordinal. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

namespace KP
variable (M : KP V) [Nonempty U] {η g i v : U}
include M

theorem slice (g i : U) : ∃ k, Levels.History.Slice V g i k := by
  have d : Def V {id} (fun z => (∃j, Mem V j i ∧ Levels.Points V z j) ∨ Levels.Points V z i) := by
    unfold Levels.Points;kp_form
  obtain ⟨k,e⟩ := M.separate g d
  refine ⟨k,fun z => (e _).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro (⟨j,m,h⟩|h)
    · exact ⟨j,.inl m,h⟩
    exact ⟨_,.inr rfl,h⟩
  rintro ⟨j,m|rfl,h⟩
  · exact .inl ⟨j,m,h⟩
  exact .inr h

theorem realLevel_exists (l : Constructible Truth.checks V) (o : Head.Ord V i) :
    ∃ b, RealLevel V i b := by
  obtain ⟨η,g,z,r,m⟩ := covers_level l i
  obtain ⟨b,v,t,p⟩ := r.2.2.1 i (.inl (M.level_bound r m o))
  obtain ⟨k,s⟩ := M.slice g i
  exact ⟨b,k,s.run r p⟩

theorem stages (l : Constructible Truth.checks V) : Nonempty (Stages V) := by
  obtain ⟨H⟩ := M.with_omega
  refine ⟨RealLevel V,H.real_level,fun _ => M.realLevel_exists l,?_,?_⟩
  · rintro i a b _ ⟨g,d⟩ ⟨k,e⟩
    exact (Levels.History.kp_unique H d e).2
  intro y
  obtain ⟨i,g,b,d,m⟩ := covers_level l y
  exact ⟨i,b,d.1,⟨g,d⟩,m⟩

theorem first_of_constructible (l : Constructible Truth.checks V)
    (o : Head.Ord V a) (u : Head.Ord V b) (h : Larger V b a) : Sep1 V a := by
  obtain ⟨L⟩ := M.stages l
  exact L.first_separation M o u h

#print axioms stages
#print axioms first_of_constructible
end KP
end
end GapStudy.Separation
