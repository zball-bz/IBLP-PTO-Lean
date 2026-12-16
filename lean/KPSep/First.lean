import KPSep.Projection

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! The first-level theorem needs no ordering of objects within a
stage. A total, uniquely defined scale of sets suffices. -/
structure Stages (V : Relation U) where
  atLevel : U → U → Prop
  description : Binary V atLevel
  full : ∀ x, Head.Ord V x → ∃ b, atLevel x b
  unique : ∀ {t b c}, Head.Ord V t → atLevel t b → atLevel t c → b=c
  covers : ∀ y, ∃ t b, Head.Ord V t ∧ atLevel t b ∧ Mem V y b

namespace Stages
variable (L : Stages V) {R : U × U → Prop}

def InStage (L : Stages V) (R : U × U → Prop) (x t : U) :=
  Head.Ord V t ∧ ∃ b, L.atLevel t b ∧ ∃ y, Mem V y b ∧ R (x,y)

theorem reindex (r : Def V (up {id} id) R) (f0 : Term Γ f) (g0 : Term Γ g) :
    Def V Γ (fun x => R (f x,g x)) :=
  r.comp (fun x => (f x,g x)) (add_map (one_map f0) g0)

variable [Nonempty U] (M : KP V)
include M

theorem check (r : Def V (up {id} id) R) :
    D1 V (up {id} id) (fun z : U × U => L.InStage R z.1 z.2) := by
  let Z := up ({id} : Set (U → U)) id
  have p := E1.bounded (V:=V) (check_Ord (Term.snd ({id} : Set (U → U)) id))
  have u := L.description.read ((Term.snd ({id} : Set (U → U)) id).fst id)
    (Term.snd _ id)
  have d : Def V (up Z id) (fun z => ∃ y, Mem V y z.2 ∧ R (z.1.1,y)) :=
    dSome (Term.snd _ _) (reindex r (((ident.fst id).fst id).fst id) (.snd _ _))
  constructor
  · exact p.and M (E1.exists' M (u.and M (E1.bounded d)))
  let Q := fun x t => ¬Head.Ord V t ∨ ∃ b, L.atLevel t b ∧ ¬∃ y, Mem V y b ∧ R (x,y)
  have q : E1 V Z (fun z => Q z.1 z.2) :=
    E1.or M (E1.bounded (check_Ord (Term.snd _ id)).neg)
      (E1.exists' M (u.and M (E1.bounded d.neg)))
  refine q.congr ?_
  rintro ⟨x,t⟩
  constructor
  · rintro (h|⟨b,h,g⟩) ⟨l,c,e,w⟩
    · exact h l
    exact g (L.unique l e h ▸ w)
  intro h
  by_cases l : Head.Ord V t
  · obtain ⟨b,k⟩ := L.full _ l
    exact .inr ⟨_,k,fun u => h ⟨l,_,k,u⟩⟩
  exact .inl l

include L in
theorem first_separation (o : Head.Ord V a) (u : Head.Ord V b)
    (h : Larger V b a) : Sep1 V a := by
  rintro P ⟨R,d,q⟩
  let T : Test V := ⟨L.InStage R,L.check M d⟩
  obtain ⟨z,w⟩ := T.separated M o u h
  refine ⟨z,fun x => (w _).trans (and_congr Iff.rfl (Iff.trans ?_ (q _).symm))⟩
  constructor
  · rintro ⟨_,_,_,_,_,y,_,e⟩
    exact ⟨y,e⟩
  rintro ⟨y,e⟩
  obtain ⟨t,b,v,c,g⟩ := L.covers y
  exact ⟨t,v,v,b,c,y,g,e⟩

#print axioms first_separation
end Stages

end
end GapStudy.Separation
