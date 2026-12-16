import KPSep.Enumerate

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

namespace Chain
variable {i j k g h : U} {D : Chain V}

theorem bound_labels [Nonempty U] (M : KP V) (o : D.OrdinalClass)
    (b : Head.Ord V a) (big : Larger V a w) {R : U → U → Prop}
    (d : Binary V R) (range : ∀ x y, D.node x → R x y → Mem V y w)
    (total : ∀ x, D.node x → ∃ y, R x y)
    (unique : ∀ x y z, D.node x → R x y → R x z → y=z)
    (inj : ∀ x z y, D.node x → D.node z → R x y → R z y → x=z) :
    ∃ s, ∀ x, D.node x → Mem V x s := by
  by_contra! none
  let F := fun i y => ∃ x, D.Ranked x i ∧ R x y
  have k : Binary V F := by
    unfold F
    refine E1.exists' M ?_
    exact ((ranked D M).read (.snd _ _) ((ident.fst id).fst id)).and M
      (d.read (.snd _ _) ((Term.snd _ id).fst id))
  apply big
  refine M.inject k ?_ ?_ ?_ ?_
  · intro i h
    obtain ⟨x,v⟩ := all_types M o none _ (PairLex.member_ord b h)
    obtain ⟨y,m⟩ := total x v.1
    exact ⟨y,x,v,m⟩
  · rintro i _ y z ⟨x,v,p⟩ ⟨u,t,q⟩
    obtain rfl := v.point M t
    exact unique _ _ _ v.1 p q
  · rintro i y _ ⟨x,v,p⟩
    exact range _ _ v.1 p
  rintro i j y _ _ ⟨x,v,p⟩ ⟨u,t,q⟩
  obtain rfl := inj _ _ _ v.1 t.1 p q
  exact v.unique M t

#print axioms bound_labels

end Chain
end
end GapStudy.Separation
