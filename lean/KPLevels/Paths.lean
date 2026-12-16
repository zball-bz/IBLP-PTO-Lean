import KPLevels.Core

/-! A fixed-width strengthening of set induction. Binary
Kuratowski fields put the immediate subformulas four or six
membership steps underneath a node. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}
namespace Core
open Parse.Descent

def lower (V : Relation U) (P : U→Prop) (k : ℕ) (x : U) :=
  ∀ y, Path V k x y → P y

variable {P₀ : U → Prop}

theorem lower_next {k : ℕ} (e : ∀ z, Mem V z x → lower V P₀ k z) :
    lower V P₀ (k+1) x :=
  fun _ ⟨_,m,t⟩ => e _ m _ t

theorem check_lower (d : Def V {id} P₀) (k : ℕ) (v : Term Γ f) :
    Def V Γ (fun x => lower V P₀ k (f x)) := by
  induction k generalizing X with
  | zero =>
    exact (d.comp _ (one_map v)).congr fun _ => ⟨fun h _ e => e ▸ h,fun h => h _ rfl⟩
  | succ k ih =>
    refine (dAll (R:=fun _ z => lower V P₀ k z) v (ih (.snd _ _))).congr ?_
    exact fun _ => ⟨lower_next,fun h a m y l => h y ⟨a,m,l⟩⟩

theorem descend (M : Core V) (d : Def V {id} P₀)
    (go : ∀ x, lower V P₀ 4 x → lower V P₀ 6 x → P₀ x) : ∀ x, P₀ x := by
  let Q := fun x => P₀ x ∧ lower V P₀ 1 x ∧ lower V P₀ 2 x ∧
    lower V P₀ 3 x ∧ lower V P₀ 4 x ∧ lower V P₀ 5 x
  have s : Def V {id} Q := d.and ((check_lower d 1 ident).and ((check_lower d 2 ident).and
    ((check_lower d 3 ident).and ((check_lower d 4 ident).and (check_lower d 5 ident)))))
  suffices h : ∀ x, Q x from fun x => (h x).1
  refine M.kp.induction (FO.small s) ?_
  intro x h
  have k := lower_next (x:=x) (fun z m => (h z m).2.2.2.1)
  exact ⟨go x k (lower_next (fun _ m => (h _ m).2.2.2.2.2)),
    fun _ ⟨_,m,e⟩ => e ▸ (h _ m).1,lower_next (fun _ m => (h _ m).2.1),
    lower_next (fun _ m => (h _ m).2.2.1),k,lower_next (fun _ m => (h _ m).2.2.2.2.1)⟩

#print axioms descend
end Core
end
end GapStudy.Separation
