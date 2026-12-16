import KPSep.Iteration

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-! A total enumeration of ordered pairs inside the given ω.
The walk starts at (0,0). It alternates (i,j) and (j,i) for
i<j, then passes from the diagonal to the next row. -/
def Turn (V : Relation U) (i j x y : U) :=
  (Mem V i j ∧ x=j ∧ y=i) ∨ (Mem V j i ∧ Check.Succ V j x ∧ y=i) ∨
  (i=j ∧ Zero V x ∧ Check.Succ V j y)

def Couple (V : Relation U) (w p : U) :=
  ∃ i, Mem V i w ∧ ∃ j, Mem V j w ∧ Graph.Pair V p i j

def Sweep (V : Relation U) (w p q : U) :=
  ∃ i, Mem V i w ∧ ∃ j, Mem V j w ∧ Graph.Pair V p i j ∧
  ∃ x, Mem V x w ∧ ∃ y, Mem V y w ∧ Graph.Pair V q x y ∧ Turn V i j x y

variable [Nonempty U]
theorem check_Turn (a : Term Γ f) (b : Term Γ f0) (c : Term Γ f1) (d : Term Γ f2) :
    Def V Γ (fun i => Turn V (f i) (f0 i) (f1 i) (f2 i)) := by unfold Turn;kp_form

theorem check_Couple (a : Term Γ f) (b : Term Γ f0) :
    Def V Γ (fun i => Couple V (f i) (f0 i)) := by unfold Couple;kp_form

theorem check_Sweep (a : Term Γ f) (b : Term Γ f0) (c : Term Γ f1) :
    Def V Γ (fun i => Sweep V (f i) (f0 i) (f1 i)) := by unfold Sweep;kp_form

namespace KP
variable (M : KP V)
include M

theorem turn (l : Head.Omega V w) (u : Mem V i w) (h : Mem V j w) :
    ∃ x y, Mem V x w ∧ Mem V y w ∧ Turn V i j x y := by
  have o := M.omega_ord l
  obtain ⟨t,s,p⟩ := l.1.2 _ h
  rcases M.compare (PairLex.member_ord o u) (PairLex.member_ord o h) with k|rfl|k
  · exact ⟨_,_,h,u,.inl ⟨k,rfl,rfl⟩⟩
  · obtain ⟨z,f,g⟩ := l.1.1
    exact ⟨_,_,f,s,.inr (.inr ⟨rfl,g,p⟩)⟩
  exact ⟨_,_,s,u,.inr (.inl ⟨k,p,rfl⟩)⟩

omit [Nonempty U] in
theorem same_turn (h : Turn V i j x y) (e : Turn V i j a b) : x=a ∧ y=b := by
  rcases h with ⟨l,rfl,rfl⟩|⟨l,q,rfl⟩|⟨rfl,t,v⟩
  · rcases e with ⟨_,rfl,rfl⟩|⟨k,_⟩|⟨rfl,_⟩
    · exact ⟨rfl,rfl⟩
    · exact (M.asymmetric l k).elim
    exact (M.no_self _ l).elim
  · rcases e with ⟨k,_⟩|⟨_,e,rfl⟩|⟨rfl,_⟩
    · exact (M.asymmetric l k).elim
    · exact ⟨M.same_succ q e,rfl⟩
    exact (M.no_self _ l).elim
  rcases e with ⟨k,_⟩|⟨k,_⟩|⟨_,r,s⟩
  · exact (M.no_self _ k).elim
  · exact (M.no_self _ k).elim
  exact ⟨M.zero_eq t r,M.same_succ v s⟩

def walk (l : Head.Omega V w) (m : Mem V z w) : Process V where
  ok := Couple V w
  start := fun x => Graph.Pair V x z z
  next := Sweep V w
  initial := ⟨_,⟨_,m,_,m,M.facts.pair_spec z z⟩,M.facts.pair_spec z z⟩
  first := fun _ _ _ p _ r => (M.facts.pair_eq p).trans (M.facts.pair_eq r).symm
  moves := by
    rintro p ⟨i,s,j,h,k⟩
    obtain ⟨x,y,a,b,v⟩ := M.turn l s h
    have c := M.facts.pair_spec x y
    exact ⟨_,⟨_,a,_,b,c⟩,_,s,_,h,k,_,a,_,b,c,v⟩
  unique := by
    rintro _ _ _ _ _ ⟨_,_,_,_,c,_,_,_,_,x,t⟩ _ ⟨_,_,_,_,d,_,_,_,_,y,k⟩
    obtain ⟨rfl,rfl⟩ := c.injective d
    obtain ⟨rfl,rfl⟩ := M.same_turn t k
    exact (M.facts.pair_eq x).trans (M.facts.pair_eq y).symm
  root := E1.bounded (by kp_form)
  rule := E1.bounded (by kp_form)
  check := A1.bounded (by kp_form)

#print axioms walk
end KP

end
end GapStudy.Separation
