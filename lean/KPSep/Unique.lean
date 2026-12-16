import KPSep.Rank

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

namespace Chain
variable {i j k g h : U} {D : Chain V}

theorem Match.restrict (v : D.Match x a g) (h : D.lt y x) (m : Mem V i a)
    (p : Graph.Entry V g y i) (o : Head.Ord V a) : D.Match y i g := by
  refine ⟨?_,?_,?_⟩
  · intro z _ e
    have l := D.trans e h
    obtain ⟨j,k,f⟩ := v.left D l
    exact ⟨j,(v.compare l k f h m p).2.mp e,f⟩
  · intro z u
    have a0 := o.1 _ m _ u
    obtain ⟨k,e,r⟩ := v.right D a0
    have b := (v.compare e a0 r h m p).2.mpr u
    exact ⟨k,D.bound b,b,r⟩
  intro s _ z i' l q t _ r j' e u
  exact v.compare (D.trans z h) (o.1 _ m _ l) q (D.trans r h) (o.1 _ m _ e) u

theorem Ranked.left (r : D.Ranked x a) (h : D.lt y x) :
    ∃ b, Mem V b a ∧ D.Ranked y b := by
  obtain ⟨_,o,g,t⟩ := r
  obtain ⟨b,k,e⟩ := t.left D h
  exact ⟨b,k,(D.domain h).1,PairLex.member_ord o k,g,t.restrict h k e o⟩

theorem Ranked.right (r : D.Ranked x a) (h : Mem V b a) :
    ∃ y, D.lt y x ∧ D.Ranked y b := by
  obtain ⟨_,o,g,t⟩ := r
  obtain ⟨y,l,e⟩ := t.right D h
  exact ⟨y,l,(D.domain l).1,PairLex.member_ord o h,g,t.restrict l h e o⟩

variable (M : KP V) [Nonempty U]
include M

theorem Ranked.incompatible (p : D.Ranked x a) (q : D.Ranked x b) (h : Mem V b a) : False := by
  let P := fun a => ∃ x, D.Ranked x a ∧ ∃ b, Mem V b a ∧ D.Ranked x b
  have v : E1 V {id} P := by
    refine E1.exists' M ?_
    refine E1.and M ((ranked D M).read (.snd _ _) (ident.fst id)) ?_
    refine E1.below_some M (ident.fst id) ?_
    exact (ranked D M).read ((Term.snd _ id).fst id) (.snd _ _)
  obtain ⟨a,⟨x,t,b,f,u⟩,z⟩ := M.minimal v.first ⟨a,x,p,b,h,q⟩
  obtain ⟨y,l,r⟩ := t.right f
  obtain ⟨c,e,w⟩ := u.left l
  exact z _ f ⟨y,r,c,e,w⟩

theorem Ranked.unique (p : D.Ranked x a) (q : D.Ranked x b) : a=b := by
  rcases M.compare p.2.1 q.2.1 with l|e|l
  · exact (q.incompatible M p l).elim
  · exact e
  exact (p.incompatible M q l).elim

theorem Ranked.order (p : D.Ranked x a) (q : D.Ranked y b) :
    D.lt x y ↔ Mem V a b := by
  constructor
  · intro h
    obtain ⟨u,l,v⟩ := q.left h
    exact v.unique M p ▸ l
  intro t
  rcases D.line p.1 q.1 with h|rfl|h
  · exact h
  · exact (q.incompatible M p t).elim
  obtain ⟨c,l,f⟩ := p.left h
  exact (q.incompatible M f (q.2.1.1 _ t _ l)).elim

theorem Ranked.point (p : D.Ranked x a) (q : D.Ranked y a) : x=y := by
  rcases D.line p.1 q.1 with h|r|h
  · exact (M.no_self _ ((p.order M q).mp h)).elim
  · exact r
  exact (M.no_self _ ((q.order M p).mp h)).elim

#print axioms Ranked.point
#print axioms Ranked.unique

end Chain
end
end GapStudy.Separation
