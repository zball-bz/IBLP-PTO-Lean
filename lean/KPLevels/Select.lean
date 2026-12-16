import KPLevels.Generation

/-! Compare two generated objects by the first depth where they
are available, breaking ties by the comparison at that depth.
This gives an internal order even though the ordinal letters or
formula codes may be nonstandard externally. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g i j k l m n o p q r s t u v w x y z η : U}

def FirstWin (V : Relation U) (w c a h x y : U) :=
  ∃ i, Mem V i w ∧ ∃ s, Mem V s a ∧ Graph.Entry V h i s ∧ Present V c s x ∧
    ∀ j, Mem V j w → ∀ t, Mem V t a → Graph.Entry V h j t → Present V c t y →
      (Mem V i j ∨ (i=j ∧ Graph.Entry V s x y))

theorem check_FirstWin [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) :
    Def V Γ (fun z => FirstWin V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  unfold FirstWin;kp_form

def Listed (V : Relation U) (a l : U) :=
  Chooses V a l ∧ ∀x, Mem V x a → Graph.Entry V l x x

namespace Depth
variable {R : Resource V c g} (D : Depth R) [Nonempty U]
include D

theorem first_same (p : FirstWin V R.H.omega c D.all D.h x y)
    (q : FirstWin V R.H.omega c D.all D.h y x) : x=y := by
  obtain ⟨i,m,s,s0,r,k,l⟩ := p
  obtain ⟨j,n,t,t0,u,v,b⟩ := q
  have f := l _ n _ t0 u v
  have e := b _ m _ s0 r k
  have ij : i=j := by
    rcases f with a|a
    · exact (e.resolve_left (R.H.kp.asymmetric a)).1.symm
    exact a.1
  subst j
  obtain rfl := D.unique m ⟨s0,r⟩ ⟨t0,u⟩
  exact (D.ready s0).1.1 _ k.1 _ v.1 (f.resolve_left (R.H.kp.no_self i)).2
    (e.resolve_left (R.H.kp.no_self i)).2

theorem first_least (l : ∃x, Mem V x b ∧ Available V c D.all x) :
    ∃u, Mem V u b ∧ ∀y, Mem V y b → FirstWin V R.H.omega c D.all D.h u y := by
  let P := fun i => Mem V i R.H.omega ∧ ∃s, Mem V s D.all ∧ Graph.Entry V D.h i s ∧
    ∃x, Mem V x b ∧ Present V c s x
  have d : Def V {id} P := by unfold P;kp_form
  obtain ⟨x,k,s,s0,w⟩ := l
  obtain ⟨i,m,a⟩ := D.covers _ s0
  obtain ⟨j,⟨n,t,p,q,z,y,v⟩,min⟩ := R.H.kp.minimal (.small d) ⟨i,m,s,s0,a.2,x,k,w⟩
  obtain ⟨u,r,e,h⟩ := (D.ready p).1.minimal R.H.kp (Def.mem ident (.const b)) ⟨z,v,y⟩
  refine ⟨u,e,fun y g => ⟨j,n,t,p,q,r,?_⟩⟩
  intro k m0 t' t0 l0 r0
  have o := R.H.ord
  rcases R.H.kp.compare (PairLex.member_ord o n) (PairLex.member_ord o m0) with f|rfl|f
  · exact .inl f
  · obtain rfl := D.unique n ⟨p,q⟩ ⟨t0,l0⟩
    exact .inr ⟨rfl,h _ r0 g⟩
  exact (min _ f ⟨m0,t',t0,l0,y,g,r0⟩).elim

theorem listed (all : ∀x, Mem V x a → Available V c D.all x) : ∃ l, Listed V a l := by
  obtain ⟨l,q⟩ := R.H.kp.relation a a (R:=FirstWin V R.H.omega c D.all D.h)
    (D1.bounded (by kp_form))
  refine ⟨l,⟨?_,?_⟩,?_⟩
  · intro x _ y _ f e
    exact D.first_same ((q _ _).mp f).2.2 ((q _ _).mp e).2.2
  · rintro b ⟨x,m,_,k⟩
    obtain ⟨d,e⟩ := R.H.kp.separate a (Def.mem ident (.const b))
    obtain ⟨u,i,f⟩ := D.first_least (b:=d) ⟨x,(e x).mpr ⟨m,k⟩,all x m⟩
    obtain ⟨j,h⟩ := (e _).mp i
    exact ⟨u,j,(q _ _).mpr ⟨j,j,f _ i⟩,h,fun y v _ p =>
      (q _ _).mpr ⟨j,v,f _ ((e _).mpr ⟨v,p⟩)⟩⟩
  intro x m
  obtain ⟨b,p⟩ := R.H.kp.facts.double x x
  have k := (p x).mpr (.inl rfl)
  obtain ⟨u,i,f⟩ := D.first_least (b:=b) ⟨x,k,all _ m⟩
  have e : u=x := ((p _).mp i).elim id id
  subst u
  exact (q _ _).mpr ⟨m,m,f _ k⟩

end Depth

theorem KP.listed (M : KP V) [Nonempty U] (l : Constructible Truth.checks V) (a : U) :
    ∃ t, Listed V a t := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨c,g,R,_,D,q⟩ := H.cover l a
  exact D.listed q

#print axioms KP.listed
end
end GapStudy.Separation
