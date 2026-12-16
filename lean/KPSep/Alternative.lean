import KPSep.RankOrFall

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-! The alternatives are disjoint, including at empty domains.
Only ordinary bounded separation is used in disjointness. -/
namespace KP
variable [Nonempty U] (M : KP V)
include M

theorem exclusive {f : U} (l : Head.Omega V w) (p : Rank V d r b g) (q : Fall V w d r f) :
    False := by
  let U0 := fun z => ∃ i, Mem V i w ∧ ∃ x, Mem V x d ∧ Graph.Entry V f i x ∧ Graph.Entry V g x z
  obtain ⟨s,h⟩ := M.separate b (P:=U0) (by unfold U0;kp_form)
  have seen (i x z) (u : Mem V i w) (k : Graph.Entry V f i x) (m : Graph.Entry V g x z) :
      Mem V z s := (h _).mpr ⟨(p.2.1.2 _).mpr ⟨_,m⟩,_,u,_,q.2.1 _ _ k,k,m⟩
  have present (i) (u : Mem V i w) : ∃ z, Mem V z s := by
    obtain ⟨x,k,_⟩ := q.1.2 _ u
    obtain ⟨z,m,_⟩ := p.2.1.1.2 _ (q.2.1 _ _ k)
    exact ⟨_,seen _ _ _ u k m⟩
  obtain ⟨i,u,_⟩ := l.1.1
  obtain ⟨z,v,e⟩ := M.facts.regular s (present _ u)
  obtain ⟨_,i,t,x,_,k,f0⟩ := (h _).mp v
  obtain ⟨j,b,r0⟩ := l.1.2 i t
  obtain ⟨y,c,_⟩ := q.1.2 j b
  obtain ⟨a,o,_⟩ := p.2.1.1.2 _ (q.2.1 _ _ c)
  exact e a ((p.2.2 _ _ _ _ o f0).2.mp (q.2.2 _ _ _ _ r0 k c)) (seen _ _ _ b c o)

theorem exact (l : Head.Omega V w) (o : Head.Ord V a)
    (s : Delta2 V w) (q : Names V a w g) (u : Sub V d a) (h : Linear V d r) :
    (∃ b f, Rank V d r b f) ↔ ¬∃ f, Fall V w d r f := by
  refine ⟨?_,fun f => (M.rank_or_fall l o s q _ _ u h).resolve_left f⟩
  rintro ⟨_,_,p⟩ ⟨_,z⟩
  exact M.exclusive l p z
end KP

theorem Sep2.delta (t : Sep2 V w) : Delta2 V w := fun _ _ e _ _ => t _ e

#print axioms KP.exact

end
end GapStudy.Separation
