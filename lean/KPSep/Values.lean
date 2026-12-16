import KPSep.Second

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

namespace Process
variable [Nonempty U] (M : KP V) (R : Process V)
include M

theorem code (w : U) : E2 V (up {id} id) (fun z : U × U => R.Value w z.1 z.2) := by
  unfold Value Run
  refine E2.exists' M (E2.exists' M (E2.and M (E2.and M
    (E2.of_pos (by e1_form)) (E2.of_neg ?_)) (E2.of_pos (E1.bounded (by kp_form)))))
  exact R.verify M (.const _) (((ident.fst id).fst id).fst id) ((Term.snd _ id).fst id)
    (Term.snd _ _)

theorem total (h : Head.Omega V w) : TotalOn V w (R.Value w) := by
  refine M.nat_induct h (someF (R:=R.Value w) (R.code M w).first)
    (fun _ z => R.value_initial M h z) ?_
  rintro x t ⟨y,u⟩ z v
  exact u.extend M h t v

theorem single (h : Head.Omega V w) : SingleOn V w (R.Value w) :=
  fun _ t _ _ p q => p.single M h t q

theorem positive (h : E1 V {id} R.ok) (w : U) : Binary V (R.Value w) := by
  unfold Binary Value Run
  refine E1.exists' M (E1.exists' M (E1.and M (E1.and M
    (by e1_form) ?_) (E1.bounded (by kp_form))))
  unfold Checks
  refine E1.below_all M (.const _) (E1.implied M (by kp_form)
    (E1.below_all M (by kp_form) (E1.implied M (by kp_form) ?_)))
  exact h.comp (one_map (Term.snd _ id))

#print axioms code
#print axioms total
#print axioms positive
end Process

end
end GapStudy.Separation
