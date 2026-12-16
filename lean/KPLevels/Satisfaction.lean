import KPLevels.Supply

/-! Collection is applied only to actual internal syntax codes.
Unions of the certified fragments give the unique truth set,
without an assumed class satisfaction predicate. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Truth
namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem supplied (a d : U) : ∃r, ∀ f n, Well V f n → Supplied V a d r f := by
  obtain ⟨c,s,w,_,_,_⟩ := H.ready a d a
  obtain ⟨b,e⟩ := H.kp.separate c (H.read_plain w)
  have all (f) (m : Mem V f b) : ∃u, Prospect V H.omega a d f u := by
    obtain ⟨_,x,n,rfl,l⟩ := (e _).mp m
    exact (H.prospect _ _ _).mp (H.build_part ((H.passage s.1 w).well_up l) a d)
  obtain ⟨t,k⟩ := H.kp.collection
    (check_Prospect (.const H.omega) (.const a) (.const d) (ident.fst id) (.snd _ _)) b all
  obtain ⟨r,q⟩ := H.kp.union t
  refine ⟨r,?_⟩
  intro f n h
  obtain ⟨x,y,rfl,rfl,u⟩ := H.syntax_closed s.1 w s h
  have l := (e _).mpr ⟨x.property,x,y,rfl,u⟩
  obtain ⟨v,g,v0,vw,va,vd,b',mb,z,mz,j,f⟩ := k _ l
  exact ⟨b',z,(q _).mpr ⟨v,g,mb⟩,(q _).mpr ⟨v,g,mz⟩,j,
    (H.part_here v0.1 vw va vd mb mz).mp f⟩

theorem joined (a d r : U) : ∃t, Joined V a d r t := by
  obtain ⟨c,s,w,ma,md,mr⟩ := H.ready a d r
  let R := fun z => ∃ b, Mem V b r ∧ ∃t, Mem V t r ∧ Mem V z t ∧ PartHere V c a d b t
  obtain ⟨t,q⟩ := H.kp.separate c (P:=R) (by unfold R;kp_form)
  refine ⟨t,fun z => (q _).trans ?_⟩
  constructor
  · rintro ⟨_,b,m,u,n,e,h⟩
    exact ⟨b,u,m,n,e,(H.part_here s.1 w ma md (s.1 _ mr _ m) (s.1 _ mr _ n)).mp h⟩
  rintro ⟨b,u,m,n,e,h⟩
  exact ⟨s.1 _ (s.1 _ mr _ n) _ e,b,m,u,n,e,
    (H.part_here s.1 w ma md (s.1 _ mr _ m) (s.1 _ mr _ n)).mpr h⟩

theorem satisfaction (a : U) : ∃d t, RowTest V a d t := by
  obtain ⟨d,k⟩ := H.valuations a
  obtain ⟨r,q⟩ := H.supplied a d
  obtain ⟨t,e⟩ := H.joined a d r
  exact ⟨d,t,e.kp_row H k q⟩

theorem unique_satisfaction (a : U) :
    ∃! p : U × U, RowTest V a p.1 p.2 := by
  obtain ⟨d,t,r⟩ := H.satisfaction a
  refine ⟨(d,t),r,?_⟩
  rintro ⟨x,y⟩ q
  exact Prod.ext (kp_row_unique H q r).1 (kp_row_unique H q r).2

#print axioms satisfaction
#print axioms unique_satisfaction
end Core
end
end GapStudy.Separation
