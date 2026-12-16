import KPLevels.Labels

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g i j k l m n o p q r s t u v w x y z η : U}
def Marked (V : Relation U) (d a f n : U) :=
  ∃ s, Mem V s d ∧ Sub V s f ∧ ∀ i, Mem V i n → ∃ y, Mem V y a ∧ Graph.Entry V s i y

theorem check_Marked [Nonempty U] (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (q : Term Γ f3) :
    Def V Γ (fun z => Marked V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold Marked;kp_form

namespace Generated
variable {R : Resource V c g} {D : Depth R} (h : Generated D d) [Nonempty U]
include h

theorem tuple (q : Val.FunctionTo V a f) (sub : Sub V a d) : Mem V f d := by
  obtain ⟨n,v,k,r⟩ := q
  have nn := v _ R.H.least.1
  have o := PairLex.member_ord R.H.ord nn
  have test : Def V {id} (fun m => Upto V n m → Marked V d a f m) := by kp_form
  have marked : ∀i, Mem V i R.H.omega → Upto V n i → Marked V d a f i := by
    refine R.H.kp.nat_induct R.H.least (.small test) ?_ ?_
    · intro x e _
      exact ⟨x,h.zero e,fun _ l => (e _ l).elim,fun _ l => (e _ l).elim⟩
    intro i l ih j s0 jn
    have m := jn.sub o ((s0 i).mpr (.inr rfl))
    obtain ⟨s,u,b,y⟩ := ih (.inl m)
    obtain ⟨x,⟨p,px,pp⟩,_⟩ := k.2 i m
    have xa := r _ _ ⟨p,px,pp⟩
    obtain ⟨t,t0⟩ := R.H.kp.adjoin s p
    refine ⟨t,h.join u (h.pair (h.number l) (sub _ xa) pp) t0,?_,?_⟩
    · intro z g
      rcases (t0 _).mp g with e|rfl
      · exact b _ e
      exact px
    intro z g
    rcases (s0 _).mp g with e|rfl
    · obtain ⟨w,w0,v,a,q⟩ := y _ e
      exact ⟨w,w0,v,(t0 _).mpr (.inl a),q⟩
    exact ⟨x,xa,p,(t0 _).mpr (.inr rfl),pp⟩
  obtain ⟨s,m,le,u⟩ := marked n nn (.inr rfl)
  have e : f=s := by
    refine R.H.ext _ _ fun z => ⟨?_,le _⟩
    intro t
    obtain ⟨i,x,w,p⟩ := k.1 _ t
    obtain ⟨y,_,b,v,l⟩ := u _ w
    obtain rfl := k.single (x:=i) (y:=x) (z:=y) ⟨z,t,p⟩ ⟨b,le _ v,l⟩
    exact R.H.same_pair l p ▸ v
  exact e.symm ▸ m

theorem extract (r : Levels.History.Runs V η g z)
    (j : Levels.Row V g i a v t) (p0 : Levels.Legal V (Truth.tests V) a v f p)
    (q : Levels.Defines V (Truth.tests V) a v t f p x)
    (x0 : Mem V x c) (e : Sub V a d) : Mem V x d := by
  obtain ⟨u,_,l,_⟩ := r.2.2.2.1 _ _ _ _ j
  have i0 := h.letter (row_coords R.safe.1 R.graph j).1 (u.ord r.1)
  obtain ⟨m,b⟩ := R.H.kp.successor i
  obtain ⟨n,y⟩ := R.H.kp.successor m
  have m0 := h.join i0 i0 b
  have n0 := h.join m0 m0 y
  obtain ⟨up,k,o,_,_,w⟩ := p0
  have p' := h.tuple ((l.1.1 _).mp up) e
  have f' := h.formula w
  exact (h _).mpr (D.call ((h _).mp n0) ((h _).mp f') ((h _).mp p') x0
    (.inr ⟨m,(y _).mpr (.inr rfl),y,.inr
      ⟨i,(b _).mpr (.inr rfl),b,R.decode j (h.sub _ p') x0 q⟩⟩))

#print axioms tuple
#print axioms extract
end Generated
end
end GapStudy.Separation
