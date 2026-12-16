import KPSep.Alternative
import KPLevels.Stages

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-! The uncountability hypothesis for the first scheme is used
only to exclude one set-sized injection. No least admissible
cutoff or collection past Δ₀ is assumed. -/
namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem first (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (u : FirstUncountable V a w) : Sep1 V w :=
  M.first_of_constructible l (M.omega_ord n) u.1 u.2.1

theorem first_surj (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (u : LeastUncountable V a w) : Sep1 V w :=
  M.first l n ((M.w1_iff n _).mp u)

theorem first_any_ordinal (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (o : Head.Ord V a) (u : ¬Small V a w) : Sep1 V w :=
  M.first_of_constructible l (M.omega_ord n) o (mt (M.small_iff (M.omega_ord n) _).mpr u)

theorem second_named (l : Head.Omega V w) (u : FirstUncountable V a w)
    (q : Names V a w g) (p : Sep2 V w) : Ranking V a w :=
  M.rank_or_fall l u.1 p.delta q

#print axioms first
#print axioms first_any_ordinal
#print axioms second_named
end KP

theorem strict_form {P : U → Prop} :
    E2 V {id} P ↔ ∃ D : (U × U) × U → Prop, Def V (up (up {id} id) id) D ∧
      ∀ x, P x ↔ ∃ i, ∀ j, D ((x,i),j) := by
  constructor
  · rintro ⟨Q,⟨D,d,h⟩,p⟩
    refine ⟨_,d.neg,fun x => (p _).trans (exists_congr fun i => ?_)⟩
    exact (not_not.symm.trans (not_congr (h (x,i)))).trans not_exists
  rintro ⟨D,d,h⟩
  refine ⟨fun z => ∀ i, D (z,i),⟨_,d.neg,fun z => ?_⟩,h⟩
  exact not_forall

#print axioms strict_form

end
end GapStudy.Separation
