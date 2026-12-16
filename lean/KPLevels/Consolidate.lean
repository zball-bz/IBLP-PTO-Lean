import KPLevels.Partial

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure Consolidated (V : Relation U) (d p a b f : U) : Prop where
  active : ∀x, Mem V x a ↔ Mem V x d ∧ Traced V d p x
  image : ImageOf V a (ReportsIn V d p) b
  graph : GraphOf V a (ReportsIn V d p) f

theorem KP.consolidate (M : KP V) [Nonempty U] (d p : U) :
    ∃a b f, Consolidated V d p a b f := by
  obtain ⟨a,k⟩ := M.separate d (P:=Traced V d p) (check_Traced (.const _) (.const _) ident)
  have t : TotalOn V a (ReportsIn V d p) :=
    fun x l => traced_iff.mp ((k _).mp l).2
  have u : SingleOn V a (ReportsIn V d p) :=
    fun _ l _ _ => ReportsIn.single M ((k _).mp l).1
  have v : Binary V (ReportsIn V d p) := E1.bounded (by kp_form)
  obtain ⟨b,m⟩ := M.image v t u
  obtain ⟨f,h⟩ := M.graph v t u
  exact ⟨a,b,f,k,m,h⟩

namespace Consolidated
variable (C : Consolidated V d p a b f)
include C

theorem report (m : Mem V x d) (e : ReportsIn V d p x z) :
    Mem V z b ∧ Graph.Entry V f x z := by
  have k := (C.active _).mpr ⟨m,traced_iff.mpr ⟨_,e⟩⟩
  exact ⟨(C.image _).mpr ⟨_,k,e⟩,(C.graph _ _).mpr ⟨k,e⟩⟩

theorem valid (m : Mem V x d) (i : Graph.Entry V f x z) :
    Sub V z b ∧ Expresses V d f x z := by
  obtain ⟨_,s,s0,c,c0,g,g0,l,n,v⟩ := (C.graph _ _).mp i
  obtain ⟨w,t⟩ := l _ m _ n v
  have lift (y r) (u : Mem V y d) (e : Mem V r z) (q : Graph.Entry V g y r) :=
    C.report u (z:=r) ⟨s,s0,c,c0,g,g0,l,w _ e,q⟩
  refine ⟨?_,?_,?_⟩
  · intro r e
    obtain ⟨y,j,_,q⟩ := t.2 _ e
    exact (lift _ _ j e q).1
  · intro y h k
    obtain ⟨r,e,q⟩ := t.1 _ h k
    exact ⟨r,e,(lift _ _ h e q).2⟩
  intro r e
  obtain ⟨y,j,u,q⟩ := t.2 _ e
  exact ⟨y,j,u,(lift _ _ j e q).2⟩

theorem single (M : KP V) [Nonempty U] (e : Graph.Entry V f x z)
    (q : Graph.Entry V f x y) : z=y := by
  obtain ⟨k,m⟩ := (C.graph _ _).mp e
  exact ReportsIn.single M ((C.active _).mp k).1 m ((C.graph _ _).mp q).2

theorem attach (M : KP V) [Nonempty U] (m : Mem V x d)
    (r : ∀y, Mem V y d → Mem V y x → Traced V d p y) : ∃s, Reports V d x s := by
  obtain ⟨z,e⟩ := M.separate b (P:=fun t =>
    ∃y, Mem V y d ∧ Mem V y x ∧ Graph.Entry V f y t) (by kp_form)
  have u : Expresses V d f x z := by
    refine ⟨?_,fun _ l => ((e _).mp l).2⟩
    intro y k j
    obtain ⟨t,v⟩ := traced_iff.mp (r _ k j)
    obtain ⟨w,h⟩ := C.report k v
    exact ⟨t,(e _).mpr ⟨w,y,k,j,h⟩,h⟩
  obtain ⟨b',w⟩ := M.adjoin b z
  obtain ⟨f',h⟩ := M.adjoin f (M.facts.pair x z)
  have sub : Sub V f f' := fun _ l => (h _).mpr (.inl l)
  have q : PartialChart V d b' f' := by
    rintro t k j _ ⟨r,l,v⟩
    rcases (h _).mp l with o|rfl
    · obtain ⟨a0,p0⟩ := C.valid k ⟨r,o,v⟩
      exact ⟨fun _ l => (w _).mpr (.inl (a0 _ l)),p0.move sub⟩
    obtain ⟨rfl,rfl⟩ := v.injective (M.facts.pair_spec x z)
    exact ⟨fun _ l => (w _).mpr (.inl ((e _).mp l).1),u.move sub⟩
  obtain ⟨s,b0⟩ := M.facts.double b' f'
  exact ⟨s,b',(b0 _).mpr (.inl rfl),f',(b0 _).mpr (.inr rfl),q,z,
    (w _).mpr (.inr rfl),_,(h _).mpr (.inr rfl),M.facts.pair_spec x z⟩

#print axioms attach
end Consolidated

theorem KP.reports (M : KP V) [Nonempty U] (d : U) :
    ∀ x, Mem V x d → ∃ s, Reports V d x s := by
  have p : FO V {id} (fun x => Mem V x d → ∃s, Reports V d x s) := by
    apply FO.imp
    · apply FO.small;kp_form
    apply foSome
    apply FO.small;kp_form
  refine M.induction p ?_
  intro x ih m
  obtain ⟨y,u⟩ := M.separate d (Def.mem ident (.const x))
  obtain ⟨r,q⟩ := M.collection (check_Reports (.const d) (ident.fst id) (.snd _ _))
    y (fun t i => ih _ ((u _).mp i).2 ((u _).mp i).1)
  obtain ⟨_,_,_,C⟩ := M.consolidate d r
  exact C.attach M m fun z j k => q _ ((u z).mpr ⟨j,k⟩)

#print axioms KP.reports
end
end GapStudy.Separation
