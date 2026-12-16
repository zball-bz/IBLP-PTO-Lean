import KPLevels.Relativize

/-! The head has the full separation and replacement schemes of
the old-head calculus, together with its choice, enumeration and
self-constructibility requirements. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Formula

def HeadRoom.core (A : HeadRoom V w z) : Core V := ⟨A.kp,w,A.least⟩

namespace HeadRoom
variable (A : HeadRoom V w z) [Nonempty U]
include A

theorem model : Head.Model (inner V z) := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ m _ => A.separate m,fun _ m _ _ => A.replace m⟩
  · intro σ ζ _
    simp (disch:=decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    intro e
    apply Subtype.ext
    apply A.kp.facts.ext
    intro t
    by_cases m : Mem V t z
    · exact e ⟨t,m⟩
    exact iff_of_false (fun l => m (A.tr _ (σ 0).property _ l))
      (fun l => m (A.tr _ (σ 1).property _ l))
  · intro σ ζ _
    simp (disch:=decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    obtain ⟨x,k,v⟩ := A.least.1.1
    exact ⟨⟨x,A.tr _ A.omega _ k⟩,fun y => v y.val⟩
  · intro σ ζ _
    simp (disch:=decide) only [pairAx,Real,real_all,real_iffF,real_alt,bel,update_self,update_of_ne]
    obtain ⟨x,k,h⟩ := A.safe.2.2 _ (σ 0).property _ (σ 1).property
    exact ⟨⟨x,k⟩,fun y => (h y.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
  · intro σ ζ _
    simp (disch:=decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,update_self,update_of_ne]
    obtain ⟨x,k,h⟩ := A.safe.2.1 _ (σ 0).property
    refine ⟨⟨x,k⟩,fun y => ?_⟩
    constructor
    · intro l
      obtain ⟨t,m,n⟩ := h.2 _ l
      exact ⟨⟨t,A.tr _ (σ 0).property _ m⟩,m,n⟩
    rintro ⟨t,m,n⟩
    exact h.1 _ m _ n
  · intro σ ζ _
    let u : Inside V z := ⟨w,A.omega⟩
    refine ⟨u,(Head.inductive_real 0 (by decide) (by decide)).mpr ?_⟩
    rw [update_self]
    exact (Inside.inductive_iff A.tr u).mpr A.least.1
  intro σ ζ _
  simp (disch:=decide) only [regAx,real_imp,real_all,Real,update_self,update_of_ne]
  rintro ⟨x,h⟩
  obtain ⟨y,m,l⟩ := A.kp.facts.regular (σ 0).val ⟨x.val,h⟩
  exact ⟨⟨y,A.tr _ (σ 0).property _ m⟩,m,fun t => l t.val⟩

theorem vl : Constructible Truth.checks (inner V z) := by
  intro x
  let H := A.core
  obtain ⟨i,g,b,r,m,i0,g0,b0⟩ := H.early_member A.construct (A.hc x.property)
  let I : Inside V z := ⟨i,(A.view _).mpr i0⟩
  let G : Inside V z := ⟨g,(A.view _).mpr g0⟩
  let B : Inside V z := ⟨b,(A.view _).mpr b0⟩
  have k := (H.test_history A.omega A.safe I G B).mpr r
  exact ⟨I,G,B,(Levels.history_iff (σ:=histEnv I G B) Truth.checks).mp k,m⟩

omit [Nonempty U] in
theorem inside_onto {a f : Inside V z} (q : Graph.Onto V f.val a.val) :
    Graph.Onto (inner V z) f a := by
  let B := A.core.passage A.tr A.omega
  intro y
  constructor
  · intro h
    obtain ⟨x,p⟩ := (q _).mp h
    obtain ⟨t,m,r⟩ := p
    let i : Inside V z := ⟨x,(coords A.tr (A.tr _ f.property _ m) r).1⟩
    exact ⟨i,(B.entry f i y).mpr ⟨_,m,r⟩⟩
  rintro ⟨x,p⟩
  exact (q _).mpr ⟨x.val,(B.entry _ _ _).mp p⟩

theorem hc_inside (name : ∀x, V 7 x x ↔ x=w) : Graph.HC (inner V z) := by
  intro u f a
  rintro ⟨x,m⟩
  obtain ⟨g,g0,p⟩ := A.enumerate a.property (x:=x.val) m
  have e := (name u.val).mp f
  let G : Inside V z := ⟨g,g0⟩
  let B := A.core.passage A.tr A.omega
  refine ⟨G,(B.onDomain G u).mpr ?_,A.inside_onto p.2⟩
  change Graph.OnDomain V g u.val
  rw [e];exact p.1

theorem ac_inside : Graph.Choice (inner V z) := by
  intro a p
  have v : ∀ x, Mem V x a.val → ∃y, Mem V y x := by
    intro x l
    obtain ⟨y,e⟩ := p ⟨x,A.tr _ a.property _ l⟩ l
    exact ⟨y.val,e⟩
  obtain ⟨g,m,q,h⟩ := A.choose a.property v
  let G : Inside V z := ⟨g,m⟩
  let B := A.core.passage A.tr A.omega
  exact ⟨G,(B.onDomain _ _).mpr q,fun x y l => h _ _ ((B.entry _ _ _).mp l)⟩

#print axioms model
#print axioms vl
#print axioms ac_inside
#print axioms hc_inside
end HeadRoom
end
end GapStudy.Separation
