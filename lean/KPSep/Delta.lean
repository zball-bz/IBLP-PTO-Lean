import KPSep.Graph

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Bounded quantifiers preserve complementary Σ₁ descriptions. -/
def D1 (V : Relation U) (Γ : Set (X → U)) (P : X → Prop) :=
  E1 V Γ P ∧ E1 V Γ (fun z => ¬ P z)

namespace D1

theorem bounded [Nonempty U] (p : Def V Γ P) : D1 V Γ P :=
  ⟨E1.bounded p,E1.bounded p.neg⟩

theorem congr (p : D1 V Γ P) (e : ∀ x, P x ↔ Q x) : D1 V Γ Q :=
  ⟨p.1.congr e,p.2.congr fun _ => not_congr (e _)⟩

theorem comp (p : D1 V Γ P) (m : Map Δ Γ π) : D1 V Δ (P ∘ π) :=
  ⟨p.1.comp m,p.2.comp m⟩

theorem neg (p : D1 V Γ P) : D1 V Γ (fun z => ¬ P z) :=
  ⟨p.2,p.1.congr fun _ => not_not.symm⟩

theorem apart {P : U → Prop} (M : KP V) (p : D1 V {id} P) (a : U) : Separated V a P :=
  M.split a p.1 p.2 (fun _ _ => not_not.symm)

variable (M : KP V)
include M

theorem and (p : D1 V Γ P) (q : D1 V Γ Q) : D1 V Γ (fun x => P x ∧ Q x) :=
  ⟨p.1.and M q.1,(p.2.or M q.2).congr fun _ => by tauto⟩

theorem or (p : D1 V Γ P) (q : D1 V Γ Q) : D1 V Γ (fun x => P x ∨ Q x) :=
  ⟨p.1.or M q.1,(p.2.and M q.2).congr fun _ => by tauto⟩

theorem imp (p : D1 V Γ P) (q : D1 V Γ Q) : D1 V Γ (fun x => P x → Q x) :=
  (p.neg.or M q).congr fun _ => by tauto

theorem iff (p : D1 V Γ P) (q : D1 V Γ Q) : D1 V Γ (fun x => P x ↔ Q x) :=
  ((p.imp M q).and M (q.imp M p)).congr fun _ => by tauto

variable [Nonempty U] {R : X → U → Prop}
theorem all (a : Term Γ f) (p : D1 V (up Γ id) (fun z => R z.1 z.2)) :
    D1 V Γ (fun x => ∀ y, Mem V y (f x) → R x y) :=
  ⟨E1.below_all M a p.1,(E1.below_some (R:=fun x y => ¬R x y) M a p.2).congr
    (fun _ => by simp)⟩

theorem some (a : Term Γ f) (p : D1 V (up Γ id) (fun z => R z.1 z.2)) :
    D1 V Γ (fun x => ∃ y, Mem V y (f x) ∧ R x y) :=
  ⟨E1.below_some M a p.1,(E1.below_all (R:=fun x y => ¬R x y) M a p.2).congr
    (fun _ => by simp)⟩

#print axioms all
#print axioms some
end D1


end
end GapStudy.Separation
