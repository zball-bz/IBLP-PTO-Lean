import KPLevels.CountRank

/-! Pair packing and disjoint leaf and node codes in the first
uncountable ordinal. Only internal sets and bounded tests appear
in decoding. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem KP.identity_injection (M : KP V) [Nonempty U] (u : Sub V a b) :
    ∃ f, Injection V a b f := by
  refine M.inject (R:=fun x y => x=y) (E1.bounded (Def.eq (ident.fst _) (.snd _ _)))
    (fun _ _ => ⟨_,rfl⟩) (fun _ _ _ _ i j => i.symm.trans j) ?_
    (fun _ _ _ _ _ i j => i.trans j.symm)
  exact fun _ _ m e => e ▸ u _ m

theorem FirstUncountable.omega (q : FirstUncountable V a w) (M : KP V)
    [Nonempty U] (l : Head.Omega V w) : Mem V w a := by
  have u := M.omega_ord l
  rcases M.compare u q.1 with j|rfl|j
  · exact j
  · exact (q.2.1 (M.identity_injection (fun _ k => k))).elim
  exact (q.2.1 (M.identity_injection (u.1 _ j))).elim

structure Packing (V : Relation U) (a : U) where
  b : U
  g : U
  square : Square V a b
  inject : Injection V b a g
  leaf : U
  node : U
  left : Mem V leaf a
  right : Mem V node a
  diff : leaf≠node

theorem KP.packing (M : KP V) [Nonempty U] (l : Head.Omega V w)
    (q : FirstUncountable V a w) : Nonempty (Packing V a) := by
  obtain ⟨b,s⟩ := M.product a a
  obtain ⟨g,d⟩ := Plane.inject (a:=a) (b:=b) ⟨q.1,s⟩ M l q
  obtain ⟨x,m,_⟩ := l.1.1
  obtain ⟨y,n,k⟩ := l.1.2 _ m
  have sub := q.1.1 _ (q.omega M l)
  exact ⟨b,g,s,d,x,y,sub _ m,sub _ n,fun t => M.no_self _ (t ▸ (k _).mpr (.inr rfl))⟩

def Digit (T : Packing V a) (x y z : U) :=
  Mem V x a ∧ Mem V y a ∧ Mem V z a ∧ ∃ p, Mem V p T.b ∧
    Graph.Pair V p x y ∧ Graph.Entry V T.g p z

def Branch (T : Packing V a) (i j k z : U) :=
  ∃ u, Mem V u a ∧ Digit T j k u ∧ ∃v, Mem V v a ∧ Digit T i u v ∧ Digit T T.node v z

theorem check_Digit [Nonempty U] (T : Packing V a) (u : Term Γ f0)
    (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Digit T (f0 z) (f1 z) (f2 z)) := by unfold Digit;kp_form

theorem check_Branch [Nonempty U] (T : Packing V a) (u : Term Γ f0)
    (v : Term Γ f1) (w : Term Γ f2) (x : Term Γ f3) :
    Def V Γ (fun z => Branch T (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold Branch;kp_form

variable {T : Packing V a}
theorem Digit.keys (p : Digit T x y z) (q : Digit T u v z) : x=u ∧ y=v := by
  obtain ⟨_,_,_,r,_,e,h⟩ := p
  obtain ⟨_,_,_,s,_,k,l⟩ := q
  obtain rfl := T.inject.2.2 _ _ _ h l
  exact e.injective k

theorem Branch.keys (p : Branch T i j k z) (q : Branch T x y t z) :
    i=x ∧ j=y ∧ k=t := by
  obtain ⟨u,_,d,v,_,e,h⟩ := p
  obtain ⟨u',_,d',v',_,e',h'⟩ := q
  obtain rfl := (h.keys h').2
  obtain ⟨m,rfl⟩ := e.keys e'
  exact ⟨m,d.keys d'⟩

theorem Branch.distinct (p : Branch T i j k z) (q : Digit T T.leaf y z) : False := by
  obtain ⟨_,_,_,_,_,_,e⟩ := p
  exact T.diff (q.keys e).1

namespace Packing
variable (T0 : Packing V a) (M : KP V)
include M

theorem digit (m : Mem V x a) (n : Mem V y a) : ∃z, Digit T0 x y z := by
  have f := M.facts.pair_spec x y
  have k := (T0.square _).mpr ⟨_,m,_,n,f⟩
  obtain ⟨z,r,u⟩ := T0.inject.1 _ k
  exact ⟨z,m,n,r,_,k,f,u⟩

theorem branch (m : Mem V i a) (n : Mem V j a) (t : Mem V k a) :
    ∃z, Mem V z a ∧ Branch T0 i j k z := by
  obtain ⟨u,d⟩ := T0.digit M n t
  obtain ⟨v,e⟩ := T0.digit M m d.2.2.1
  obtain ⟨z,h⟩ := T0.digit M T0.right e.2.2.1
  exact ⟨z,h.2.2.1,u,d.2.2.1,d,v,e.2.2.1,e,h⟩
end Packing

#print axioms KP.packing
#print axioms Branch.keys
end
end GapStudy.Separation
