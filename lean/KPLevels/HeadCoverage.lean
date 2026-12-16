import KPLevels.CountablePacking

/-! For a history at a countable ordinal, the union of its rows
is transitive and countable. This suffices for the hereditary
bound without assuming the stages increase in advance. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Occurs (V : Relation U) (c g x : U) :=
  ∃i, Mem V i c ∧ ∃b, Mem V b c ∧ ∃v, Mem V v c ∧ ∃t, Mem V t c ∧
    Levels.Row V g i b v t ∧ Mem V x b

theorem check_Occurs [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Occurs V (f0 z) (f1 z) (f2 z)) := by
  unfold Occurs;kp_form
  apply check_RowFact <;> kp_form

def RowsUnion (V : Relation U) (g b : U) :=
  ∀x, Mem V x b ↔ ∃i a v t, Levels.Row V g i a v t ∧ Mem V x a

theorem Resource.rows_union (R : Resource V c g) [Nonempty U] :
    ∃b, RowsUnion V g b := by
  obtain ⟨b,h⟩ := R.H.kp.separate c (P:=Occurs V c g)
    (check_Occurs (.const c) (.const g) ident)
  refine ⟨b,fun x => (h x).trans ?_⟩
  constructor
  · rintro ⟨_,i,_,a,_,v,_,t,_,e,m⟩
    exact ⟨_,_,_,_,e,m⟩
  rintro ⟨i,a,v,t,e,m⟩
  obtain ⟨k,l,n,q⟩ := row_coords R.safe.1 R.graph e
  exact ⟨R.safe.1 _ l _ m,i,k,a,l,v,n,t,q,e,m⟩

def LabeledRows (V : Relation U) (g d b i : U) :=
  ∀a v t, Levels.Row V g i a v t → ∀x, Mem V x a → Mem V x d ∧ Sub V x b

theorem rowlabels_fo [Nonempty U] (g d b : U) : FO V {id} (LabeledRows V g d b) := by
  unfold LabeledRows
  apply foAll;apply foAll;apply foAll;apply FO.imp
  · apply fo_row <;> kp_form
  apply FO.small;kp_form

namespace Letters
variable {R : Resource V c g} (L : Letters R a d) [Nonempty U]
include L

theorem labels (r : Levels.History.Runs V η g z) (u : Sub V η a) (l : RowsUnion V g b) :
    ∀ i, LabeledRows V g d b i := by
  refine R.H.kp.induction (rowlabels_fo g d b) ?_
  intro i ih f v t j x m
  obtain ⟨s,_,_,vac,lim,nxt⟩ := r.2.2.2.1 _ _ _ _ j
  by_cases q : Levels.Vacant V i
  · exact (vac q _ m).elim
  by_cases p : ∃k, Levels.Before V k i
  · obtain ⟨k,y⟩ := p
    have k0 := s.down r.1 y.1
    obtain ⟨B,w,h,e⟩ := r.2.2.1 _ (.inl k0)
    obtain ⟨F,P,⟨vp,_,_,_,_,well⟩,o⟩ := (nxt k y _ _ _ e).1 x m
    have b0 : Sub V B d := fun z l => (ih k y.1 _ _ _ e z l).1
    have xc := R.safe.1 _ (row_coords R.safe.1 R.graph j).2.1 _ m
    have p0 := L.tuples (r.2.2.2.1 _ _ _ _ e).2.2.1.1 b0 _ vp
    have i0 := L.ord _ (u _ k0)
    obtain ⟨m,q0⟩ := R.H.kp.successor k
    obtain ⟨n,q1⟩ := R.H.kp.successor m
    have m0 := L.join i0 i0 q0
    have n0 := L.join m0 m0 q1
    exact ⟨L.call n0 (L.formula well) p0 xc (.inr ⟨m,(q1 _).mpr (.inr rfl),q1,.inr
      ⟨k,(q0 _).mpr (.inr rfl),q0,R.decode e (L.sub _ p0) xc o⟩⟩),
      fun z l0 => (l _).mpr ⟨_,_,_,_,e,((o z).mp l0).1⟩⟩
  obtain ⟨k,e,B,w,h,y,z⟩ := (lim ⟨q,p⟩ x).mp m
  exact ih k e _ _ _ y x z

theorem total (r : Levels.History.Runs V η g z) (u : Sub V η a) (l : RowsUnion V g b) :
    Head.Trans V b ∧ Sub V b d := by
  have q (x) (m : Mem V x b) : Mem V x d ∧ Sub V x b := by
    obtain ⟨i,f,v,t,p,n⟩ := (l _).mp m
    exact L.labels r u l _ _ _ _ p _ n
  exact ⟨fun _ m => (q _ m).2,fun _ m => (q _ m).1⟩

end Letters

#print axioms Letters.total
end
end GapStudy.Separation
