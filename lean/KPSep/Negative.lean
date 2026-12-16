import KPSep.Reductions

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


namespace A1

theorem neg (p : E1 V Γ P) : A1 V Γ (fun x => ¬P x) :=
  p.congr fun _ => not_not.symm

theorem bounded [Nonempty U] (p : Def V Γ P) : A1 V Γ P := E1.bounded p.neg

theorem first (p : A1 V Γ P) : FO V Γ P :=
  (E1.first p).neg.congr fun _ => not_not

theorem comp (p : A1 V Γ P) (m : Map Δ Γ π) : A1 V Δ (P ∘ π) := E1.comp p m

theorem and (M : KP V) (p : A1 V Γ P) (q : A1 V Γ Q) : A1 V Γ (fun x => P x ∧ Q x) :=
  (E1.or M p q).congr fun _ => by tauto

theorem imply [Nonempty U] (M : KP V) (p : Def V Γ P) (q : A1 V Γ Q) :
    A1 V Γ (fun x => P x → Q x) :=
  (E1.and M (E1.bounded p) q).congr fun _ => by tauto

theorem below_all [Nonempty U] {R : X → U → Prop} (M : KP V) (a : Term Γ f)
    (p : A1 V (up Γ id) (fun z => R z.1 z.2)) :
    A1 V Γ (fun x => ∀ y, Mem V y (f x) → R x y) :=
  (E1.below_some (R:=fun x y => ¬ R x y) M a p).congr fun _ => by simp

theorem below_some {R : X → U → Prop} (M : KP V) (a : Term Γ f)
    (p : A1 V (up Γ id) (fun z => R z.1 z.2)) :
    A1 V Γ (fun x => ∃ y, Mem V y (f x) ∧ R x y) :=
  (E1.below_all (R:=fun x y => ¬ R x y) M a p).congr fun _ => by simp

end A1

variable (R : Process V) [Nonempty U] (M : KP V)
include M

theorem e1_Steps (p : Term Γ f) (q : Term Γ g) (r : Term Γ h) (s : Term Γ i) :
    E1 V Γ (fun z => R.Steps (f z) (g z) (h z) (i z)) := by
  unfold Process.Steps
  e1_form

theorem Process.verify (p : Term Γ f) (q : Term Γ g) (r : Term Γ h) (s : Term Γ i) :
    A1 V Γ (fun z => R.Checks (f z) (g z) (h z) (i z)) := by
  unfold Process.Checks
  refine A1.below_all M p (A1.imply M (by kp_form)
    (A1.below_all M (r.fst id) (A1.imply M (by kp_form) ?_)))
  exact R.check.comp (one_map (.snd _ _))

#print axioms e1_Steps
#print axioms Process.verify

end
end GapStudy.Separation
