import KPLevels.LevelSize
import KPSep.Result

/-! Combining the independent verified parts of sections 9.1 and
9.3. In particular, no labeling hypothesis is left in the bounded
ranking-or-descent conclusion. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem second_of_constructible (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (u : FirstUncountable V a w) (s : Delta2 V w) : Ranking V a w := by
  obtain ⟨_,h⟩ := M.w1_names l n u
  exact M.rank_or_fall n u.1 s h

theorem second_strict (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (u : FirstUncountable V a w) (s : Sep2 V w) : Ranking V a w :=
  M.second_of_constructible l n u s.delta

theorem second_surjective (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (u : LeastUncountable V a w) (s : Delta2 V w) : Ranking V a w :=
  M.second_of_constructible l n ((M.w1_iff n _).mp u) s

theorem exact_of_constructible (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (q : FirstUncountable V a w) (s : Delta2 V w) (u : Sub V d a) (h : Linear V d r) :
    (∃ b f, Rank V d r b f) ↔ ¬∃ f, Fall V w d r f := by
  obtain ⟨_,j⟩ := M.w1_names l n q
  exact M.exact n q.1 s j u h

#print axioms first
#print axioms second_of_constructible
#print axioms second_strict
#print axioms exact_of_constructible
end KP
end
end GapStudy.Separation
