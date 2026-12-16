import KPLevels.Witness

/-! Membership collapse on a restricted set. A local chart need
only contain the chosen point and be closed under the members of
that point that are in the restriction. Charts agree on overlaps
by the model's set induction. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Expresses (V : Relation U) (d f x z : U) :=
  (∀ y, Mem V y d → Mem V y x → ∃ t, Mem V t z ∧ Graph.Entry V f y t) ∧
  ∀ t, Mem V t z → ∃y, Mem V y d ∧ Mem V y x ∧ Graph.Entry V f y t

def PartialChart (V : Relation U) (d b f : U) :=
  ∀x, Mem V x d → ∀z, Mem V z b → Graph.Entry V f x z → Sub V z b ∧ Expresses V d f x z

def SectionAt (V : Relation U) (d s x z : U) :=
  ∃b, Mem V b s ∧ ∃f, Mem V f s ∧ PartialChart V d b f ∧ Mem V z b ∧ Graph.Entry V f x z

def Reports (V : Relation U) (d x s : U) :=
  ∃b, Mem V b s ∧ ∃f, Mem V f s ∧ PartialChart V d b f ∧ ∃z, Mem V z b ∧ Graph.Entry V f x z

def ReportsIn (V : Relation U) (d p x z : U) := ∃s, Mem V s p ∧ SectionAt V d s x z

def Traced (V : Relation U) (d p x : U) := ∃s, Mem V s p ∧ Reports V d x s

theorem check_Expresses [Nonempty U] (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) :
    Def V Γ (fun z => Expresses V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold Expresses;kp_form

theorem check_PartialChart [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => PartialChart V (f0 z) (f1 z) (f2 z)) := by unfold PartialChart;kp_form

theorem check_SectionAt [Nonempty U] (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) :
    Def V Γ (fun z => SectionAt V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold SectionAt;kp_form

theorem check_Reports [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Reports V (f0 z) (f1 z) (f2 z)) := by unfold Reports;kp_form

theorem check_ReportsIn [Nonempty U] (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) :
    Def V Γ (fun z => ReportsIn V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold ReportsIn;kp_form

theorem check_Traced [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Traced V (f0 z) (f1 z) (f2 z)) := by unfold Traced;kp_form

theorem Expresses.move (p : Expresses V d f x z) (l : Sub V f g) : Expresses V d g x z :=
  ⟨fun _ m h => let ⟨t,u,v⟩ := p.1 _ m h; ⟨t,u,l.move v⟩,
    fun _ m => let ⟨y,u,v,w⟩ := p.2 _ m; ⟨y,u,v,l.move w⟩⟩

theorem PartialChart.compare (p : PartialChart V d b f) (q : PartialChart V d c g)
    (M : KP V) [Nonempty U] (u : Mem V x d) (l : Mem V z b) (r : Mem V t c)
    (i : Graph.Entry V f x z) (j : Graph.Entry V g x t) : z=t := by
  have e : Def V {id} (fun x => Mem V x d → ∀z, Mem V z b → Graph.Entry V f x z →
    ∀t, Mem V t c → Graph.Entry V g x t → z=t) := by kp_form
  refine M.induction (.small e) ?_ x u z l i t r j
  intro x ih m z k h t a w
  obtain ⟨e0,j0⟩ := p _ m _ k h
  obtain ⟨e1,j1⟩ := q _ m _ a w
  apply M.facts.ext
  intro v
  constructor
  · intro v0
    obtain ⟨y,y0,l,r⟩ := j0.2 _ v0
    obtain ⟨s,s0,b⟩ := j1.1 _ y0 l
    exact (ih _ l y0 _ (e0 _ v0) r _ (e1 _ s0) b).symm ▸ s0
  intro v0
  obtain ⟨y,y0,l,r⟩ := j1.2 _ v0
  obtain ⟨s,s0,b⟩ := j0.1 _ y0 l
  exact ih _ l y0 _ (e0 _ s0) b _ (e1 _ v0) r ▸ s0

theorem ReportsIn.single (M : KP V) [Nonempty U] (m : Mem V x d)
    (h : ReportsIn V d p x z) (k : ReportsIn V d p x t) : z=t := by
  obtain ⟨_,_,_,_,_,_,p,v,r⟩ := h
  obtain ⟨_,_,_,_,_,_,q,u,l⟩ := k
  exact p.compare q M m v u r l

theorem traced_iff : Traced V d p x ↔ ∃z, ReportsIn V d p x z := by
  constructor
  · rintro ⟨s,m,b,n,f,q,c,z,u,v⟩
    exact ⟨z,s,m,b,n,f,q,c,u,v⟩
  rintro ⟨z,s,m,b,n,f,q,c,u,v⟩
  exact ⟨s,m,b,n,f,q,c,z,u,v⟩

#print axioms PartialChart.compare
end
end GapStudy.Separation
