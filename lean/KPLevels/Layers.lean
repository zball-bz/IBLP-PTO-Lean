import KPLevels.Apply

/-! Every actual level and its entire history exist in bare KP.
The full graph for an internal ordinal is a compatible union of
histories collected by a strict Σ₁ graph, followed by one new row.
No use of constructibility or of an uncountable ordinal occurs. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Levels.History

namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem earlier (o : Head.Ord V i) (h : ∀j, Mem V j i → ∃a, RealLevel V j a) :
    ∃g, Past V i g := by
  let R := fun j k => ∃a, Runs V j k a
  have d : Binary V R := E1.exists' H.kp
    (H.read_history ((ident.fst id).fst id) ((Term.snd _ id).fst id) (.snd _ _))
  have t : TotalOn V i R := by
    intro j m
    obtain ⟨a,v,e⟩ := h _ m
    exact ⟨v,a,e⟩
  have s : SingleOn V i R := by
    rintro j _ k v ⟨a,p⟩ ⟨b,q⟩
    exact (kp_unique H p q).1
  obtain ⟨p,e⟩ := H.kp.image d t s
  obtain ⟨g,a⟩ := H.kp.union p
  have pool : Pool V p i g := by
    intro y
    refine (a _).trans ?_
    constructor
    · rintro ⟨k,l,m⟩
      obtain ⟨j,v,x,r⟩ := (e _).mp l
      exact ⟨j,k,x,v,l,r,m⟩
    rintro ⟨_,_,_,_,l,_,m⟩
    exact ⟨_,l,m⟩
  refine ⟨g,pool.kp_past H o ?_⟩
  intro j m
  obtain ⟨x,k,r⟩ := h _ m
  exact ⟨k,x,(e _).mpr ⟨_,m,x,r⟩,r⟩

theorem rows (g : U) : ∃a, RowsUnion V g a := by
  obtain ⟨c,s,_,r,_,_⟩ := H.ready g g g
  obtain ⟨a,h⟩ := H.kp.separate c (P:=Occurs V c g)
    (check_Occurs (.const c) (.const g) ident)
  refine ⟨a,fun x => (h x).trans ?_⟩
  constructor
  · rintro ⟨_,i,_,b,_,v,_,t,_,e,m⟩
    exact ⟨_,_,_,_,e,m⟩
  rintro ⟨i,b,v,t,e,m⟩
  obtain ⟨k,l,n,q⟩ := row_coords s.1 r e
  exact ⟨s.1 _ l _ m,i,k,b,l,v,n,t,q,e,m⟩

theorem fresh_row (o : Head.Ord V i) (h : Past V i g) :
    ∃a v t, Fresh V i g a v t := by
  by_cases q : ∃j, Levels.Before V j i
  · obtain ⟨j,m⟩ := q
    obtain ⟨b,w,s,e⟩ := h.2.1 _ m.1
    obtain ⟨a,l⟩ := H.def_set b w s
    obtain ⟨v,t,u⟩ := H.satisfaction a
    refine ⟨a,v,t,u,fun p => (p _ m.1).elim,fun r => (r.2 ⟨j,m⟩).elim,?_⟩
    intro k p x y z d
    have v {k} (u : Levels.Before V k i) : Check.Succ V k i :=
      fun t => ⟨u.2 t,fun f => f.elim (o.1 _ u.1 _) (fun e => e.symm ▸ u.1)⟩
    obtain rfl := H.kp.same_pred (v m) (v p)
    obtain ⟨rfl,rfl,rfl⟩ := (h.2.2 _ _ _ _ d).2.1 _ _ _ e
    exact l
  obtain ⟨a,v⟩ := H.rows g
  obtain ⟨b,t,u⟩ := H.satisfaction a
  refine ⟨a,b,t,u,?_,?_,fun j p => (q ⟨_,p⟩).elim⟩
  · intro k x e
    obtain ⟨_,_,_,_,r,_⟩ := (v _).mp e
    exact k _ (h.below r)
  intro _ x
  refine (v _).trans ?_
  exact ⟨fun ⟨j,y,d,s,f,e⟩ => ⟨j,h.below f,y,d,s,f,e⟩,
    fun ⟨j,_,y,d,s,f,e⟩ => ⟨j,y,d,s,f,e⟩⟩

theorem layers : ∀ i, Head.Ord V i → ∃a, RealLevel V i a := by
  have d : FO V {id} (fun i => Head.Ord V i → ∃a, RealLevel V i a) :=
    (FO.small (check_Ord ident)).imp (E1.exists' H.kp H.real_level).first
  refine H.kp.induction d ?_
  intro i ih o
  obtain ⟨g,h⟩ := H.earlier o (fun j m => ih j m (PairLex.member_ord o m))
  obtain ⟨a,v,t,f⟩ := H.fresh_row o h
  exact ⟨a,h.kp_finish H o f⟩

end Core

theorem KP.layers (M : KP V) [Nonempty U] (o : Head.Ord V i) :
    ∃! a, RealLevel V i a := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨a,p⟩ := H.layers i o
  refine ⟨a,p,?_⟩
  rintro b ⟨h,k⟩
  obtain ⟨g,r⟩ := p
  exact (kp_unique H k r).2

#print axioms Core.layers
#print axioms KP.layers
end
end GapStudy.Separation
