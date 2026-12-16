import KPLevels.Domain

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse.Descent
namespace Core
variable {P₀ : U → Prop}

theorem fo_lower (d : FO V {id} P₀) (k : ℕ) (v : Term Γ f0) :
    FO V Γ (fun x => lower V P₀ k (f0 x)) := by
  induction k generalizing X with
  | zero =>
    exact (d.comp (one_map v)).congr fun _ => ⟨fun h _ e => e ▸ h,fun h => h _ rfl⟩
  | succ k ih =>
    have e : FO V Γ (fun x => ∀y, Mem V y (f0 x) → lower V P₀ k y) :=
      foAll ((FO.small (Def.mem (.snd _ _) (v.fst id))).imp (ih (.snd _ _)))
    exact e.congr fun _ => ⟨lower_next,fun h a m y l => h y ⟨a,m,l⟩⟩

theorem deep (M : Core V) (d : FO V {id} P₀)
    (go : ∀ x, lower V P₀ 4 x → lower V P₀ 6 x → P₀ x) : ∀ x, P₀ x := by
  let Q := fun x => P₀ x ∧ lower V P₀ 1 x ∧ lower V P₀ 2 x ∧
    lower V P₀ 3 x ∧ lower V P₀ 4 x ∧ lower V P₀ 5 x
  have s : FO V {id} Q := d.both ((fo_lower d 1 ident).both ((fo_lower d 2 ident).both
    ((fo_lower d 3 ident).both ((fo_lower d 4 ident).both (fo_lower d 5 ident)))))
  suffices h : ∀ x, Q x from fun x => (h x).1
  refine M.kp.induction s ?_
  intro x h
  have k := lower_next (x:=x) (fun z m => (h z m).2.2.2.1)
  exact ⟨go x k (lower_next (fun _ m => (h _ m).2.2.2.2.2)),
    fun _ ⟨_,m,e⟩ => e ▸ (h _ m).1,lower_next (fun _ m => (h _ m).2.1),
    lower_next (fun _ m => (h _ m).2.2.1),k,lower_next (fun _ m => (h _ m).2.2.2.2.1)⟩

theorem room4 (H : Core V) [Nonempty U] (a b d t : U) :
    ∃c, SafeHull V c ∧ Mem V H.omega c ∧ Mem V a c ∧ Mem V b c ∧ Mem V d c ∧ Mem V t c := by
  obtain ⟨p,i⟩ := H.kp.facts.double d t
  obtain ⟨c,s,w,x,y,z⟩ := H.ready a b p
  exact ⟨c,s,w,x,y,s.1 _ z _ ((i _).mpr (.inl rfl)),s.1 _ z _ ((i _).mpr (.inr rfl))⟩

#print axioms deep
end Core
end
end GapStudy.Separation
