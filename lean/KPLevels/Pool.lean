import KPLevels.Depth

/-! The union of the diagonal domains is closed under the
partial evaluator. A common finite depth is found internally by
comparing the indices of the three already generated values. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Available (V : Relation U) (c a x : U) := ∃ s, Mem V s a ∧ Present V c s x

theorem check_Available [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Available V (f0 z) (f1 z) (f2 z)) := by unfold Available;kp_form

def Expands (V : Relation U) (c s t : U) :=
  ∀x, Mem V x c → Graph.Entry V s x x → Graph.Entry V t x x

theorem check_Expands [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Expands V (f0 z) (f1 z) (f2 z)) := by unfold Expands;kp_form

theorem Expands.trans (h : Expands V c r s) (d : Expands V c s t) : Expands V c r t :=
  fun x m e => d x m (h x m e)

theorem Expands.move (h : Expands V c s t) (d : Present V c s x) : Present V c t x :=
  ⟨d.1,h _ d.1 d.2⟩

namespace Depth
variable {R : Resource V c g} (D : Depth R) [Nonempty U]
include D

theorem expands (q : Mem V s D.all) (k : TableStep V c g D.square s t) :
    Expands V c s t := by
  intro x e d
  obtain ⟨z,u,v⟩ := R.H.least.1.1
  have w := (D.ready q).2 z (R.safe.1 _ R.omega _ u) (Natural.zero v).1
  exact (k.produces R.H.kp D.sq (D.ready q).1 (r:=z) (x:=x) (y:=x)
    ⟨w,⟨e,d⟩,⟨e,d⟩,e,.inl ⟨v,rfl⟩⟩).2

theorem monotone (i0 : Mem V i R.H.omega) (p : Located V D.all D.h i s) :
    ∀ j, Mem V j R.H.omega → Mem V i j → ∀ t, Located V D.all D.h j t → Expands V c s t := by
  have h : Def V {id} (fun j => Mem V i j → ∀ t, Mem V t D.all →
    Graph.Entry V D.h j t → Expands V c s t) := by kp_form
  have q := R.H.kp.nat_induct R.H.least (.small h) (fun _ e m => (e _ m).elim)
    (fun j m ih k l v t t0 g0 => by
      obtain ⟨u,r⟩ := D.total j m
      have b := D.expands r.1 (D.next m l r ⟨t0,g0⟩)
      rcases (l _).mp v with e|rfl
      · exact (ih e u r.1 r.2).trans b
      exact D.unique i0 r p ▸ b)
  exact fun _ m l _ t => q _ m l _ t.1 t.2

theorem common (q : Mem V s D.all) (h : Mem V t D.all) :
    ∃ u, Mem V u D.all ∧ Expands V c s u ∧ Expands V c t u := by
  obtain ⟨i,m,p⟩ := D.covers _ q
  obtain ⟨j,n,r⟩ := D.covers _ h
  have o := R.H.ord
  rcases R.H.kp.compare (PairLex.member_ord o m) (PairLex.member_ord o n) with l|rfl|l
  · exact ⟨_,h,D.monotone m p _ n l _ r,fun _ _ e => e⟩
  · obtain rfl := D.unique m p r
    exact ⟨_,h,fun _ _ e => e,fun _ _ e => e⟩
  exact ⟨_,q,fun _ _ e => e,D.monotone n r _ m l _ p⟩

theorem available (m : Mem V x c) (o : Head.Ord V x) : Available V c D.all x := by
  obtain ⟨i,l,_⟩ := R.H.least.1.1
  obtain ⟨s,k⟩ := D.total _ l
  exact ⟨s,k.1,(D.ready k.1).2 _ m o⟩

theorem call (r0 : Available V c D.all r) (x0 : Available V c D.all x)
    (y0 : Available V c D.all y) (m : Mem V z c) (f : Call V c g r x y z) :
    Available V c D.all z := by
  obtain ⟨u,u0,a⟩ := r0
  obtain ⟨v,v0,b⟩ := x0
  obtain ⟨w,w0,d⟩ := y0
  obtain ⟨p,k,l,q⟩ := D.common u0 v0
  obtain ⟨s,h,e,t⟩ := D.common k w0
  obtain ⟨i,i0,j⟩ := D.covers _ h
  obtain ⟨n,n0,o⟩ := R.H.least.1.2 i i0
  obtain ⟨next,r1⟩ := D.total _ n0
  exact ⟨next,r1.1,(D.next i0 o j r1).produces R.H.kp D.sq (D.ready h).1
    ⟨e.move (l.move a),e.move (q.move b),t.move d,m,f⟩⟩

theorem set : ∃ d, ∀x, Mem V x d ↔ Available V c D.all x := by
  obtain ⟨d,h⟩ := R.H.kp.separate c (P:=fun x => Available V c D.all x) (by kp_form)
  exact ⟨d,fun x => (h x).trans
    (and_iff_right_of_imp fun ⟨_,_,l⟩ => l.1)⟩

#print axioms common
#print axioms call
end Depth
end
end GapStudy.Separation
