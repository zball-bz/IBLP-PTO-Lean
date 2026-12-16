import KPSep.Check

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


variable [Nonempty U]

theorem check_Trans (p : Term Γ f) : Def V Γ (fun x => Head.Trans V (f x)) := by
  unfold Head.Trans
  kp_form

theorem check_Ord (p : Term Γ f) : Def V Γ (fun x => Head.Ord V (f x)) := by
  unfold Head.Ord
  kp_form

theorem check_Succ (p : Term Γ f) (u : Term Γ g) :
    Def V Γ (fun x => Check.Succ V (f x) (g x)) := by
  have m : Def V Γ (fun x => Mem V (f x) (g x) ∧
      (∀ z, Mem V z (f x) → Mem V z (g x)) ∧
      ∀ z, Mem V z (g x) → Mem V z (f x) ∨ z=f x) := by kp_form
  refine m.congr ?_
  intro x
  constructor
  · rintro ⟨a,b,c⟩ z
    exact ⟨c z,by rintro (e|rfl);exact b _ e;exact a⟩
  intro h
  exact ⟨(h _).mpr (.inr rfl),fun _ k => (h _).mpr (.inl k),fun z => (h z).mp⟩

def Sub (V : Relation U) (a b : U) := ∀ z, Mem V z a → Mem V z b
theorem check_Sub (p : Term Γ f) (u : Term Γ g) :
    Def V Γ (fun x => Sub V (f x) (g x)) := by unfold Sub;kp_form

def SumOf (V : Relation U) (a b : U) :=
  (∀ z, Mem V z a → ∀ x, Mem V x z → Mem V x b) ∧
  ∀ x, Mem V x b → ∃ z, Mem V z a ∧ Mem V x z

theorem check_SumOf (p : Term Γ f) (u : Term Γ g) :
    Def V Γ (fun x => SumOf V (f x) (g x)) := by unfold SumOf;kp_form

#print axioms check_Ord
#print axioms check_SumOf

end
end GapStudy.Separation
