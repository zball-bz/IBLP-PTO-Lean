import KPSep.Existential

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


namespace E1
variable (M : KP V)
include M

theorem below_all {R : X → U → Prop} (a : Term Γ f)
    (p : E1 V (up Γ id) (fun z => R z.1 z.2)) :
    E1 V Γ (fun x => ∀ y, Mem V y (f x) → R x y) := by
  obtain ⟨Q,v,b⟩ := p
  have d : Def V (up Γ id) (fun z => ∀ y, Mem V y (f z.1) →
      ∃ t, Mem V t z.2 ∧ Q ((z.1,y),t)) := by
    refine dAll (a.fst id) (dSome ((Term.snd _ id).fst id) ?_)
    exact v.comp (fun z : ((X × U) × U) × U => ((z.1.1.1,z.1.2),z.2))
      (join_map ((Map.fst Γ id).trans ((Map.fst _ id).trans (Map.fst _ id)))
        ((Term.snd _ id).fst id) (.snd _ _))
  refine ⟨_,d,fun x => ?_⟩
  have m : Def V (up {id} id) (fun z : U × U => Q ((x,z.1),z.2)) :=
    v.comp _ (join_map (empty_map Γ x) (ident.fst id) (Term.snd _ id))
  constructor
  · intro h
    exact M.collection m _ (fun y t => (b (x,y)).mp (h y t))
  rintro ⟨c,k⟩ y t
  obtain ⟨s,_,e⟩ := k _ t
  exact (b (x,y)).mpr ⟨s,e⟩

theorem below_some [Nonempty U] {R : X → U → Prop} (a : Term Γ f)
    (p : E1 V (up Γ id) (fun z => R z.1 z.2)) :
    E1 V Γ (fun x => ∃ y, Mem V y (f x) ∧ R x y) :=
  exists' M ((bounded (Def.mem (Term.snd _ id) (a.fst id))).and M p)

theorem collect {P : U × U → Prop} (p : E1 V (up {id} id) P)
    (a : U) : Collected V a P := by
  obtain ⟨Q,v,b⟩ := p
  have d : Def V (up {id} id) (fun z : U × U =>
      ∃ y, Mem V y z.2 ∧ ∃ w, Mem V w z.2 ∧ Q ((z.1,y),w)) := by
    refine dSome (.snd _ _) (dSome ((Term.snd _ id).fst _) ?_)
    exact v.comp (fun z : ((U × U) × U) × U => ((z.1.1.1,z.1.2),z.2))
      (join_map ((Map.fst {id} id).trans ((Map.fst _ id).trans (Map.fst _ id)))
        ((Term.snd _ id).fst id) (.snd _ _))
  intro h
  have t : ∀ x, Mem V x a → ∃ c y, Mem V y c ∧ ∃ w, Mem V w c ∧ Q ((x,y),w) := by
    intro x l
    obtain ⟨y,g⟩ := h x l
    obtain ⟨w,p⟩ := (b _).mp g
    obtain ⟨c,k⟩ := M.facts.double y w
    exact ⟨c,y,(k _).mpr (.inl rfl),w,(k _).mpr (.inr rfl),p⟩
  obtain ⟨e,r⟩ := M.collection d _ t
  obtain ⟨s,u⟩ := M.union e
  refine ⟨s,?_⟩
  intro x l
  obtain ⟨c,k,y,m,w,_,v⟩ := r _ l
  exact ⟨y,(u _).mpr ⟨c,k,m⟩,(b _).mpr ⟨w,v⟩⟩

#print axioms collect
#print axioms below_all
end E1

theorem E1.implied (M : KP V) [Nonempty U] (p : Def V Γ P) (q : E1 V Γ Q) :
    E1 V Γ (fun x => P x → Q x) :=
  ((E1.bounded p.neg).or M q).congr fun _ => by tauto

end
end GapStudy.Separation
