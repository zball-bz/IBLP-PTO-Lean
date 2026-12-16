import KPLevels.Head

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem Injection.add (q : Injection V t w g) (M : KP V) [Nonempty U]
    (n : Head.Omega V w) (p : Adjoins V t x b) : ∃ h, Injection V b w h := by
  let R := fun y i => (y=x ∧ Zero V i) ∨
    Mem V y t ∧ ∃j, Mem V j w ∧ Graph.Entry V g y j ∧ Check.Succ V j i
  have d : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R;kp_form
  suffices h : Nonempty (Labeling V b w) from h.elim fun h => h.pin M (M.omega_ord n)
  refine ⟨R,d,?_,?_⟩
  · intro z m
    rcases (p z).mp m with l|rfl
    · obtain ⟨j,h,u⟩ := q.1 _ l
      obtain ⟨i,s,v⟩ := n.1.2 _ h
      exact ⟨i,s,.inr ⟨l,j,h,u,v⟩⟩
    obtain ⟨i,s,v⟩ := n.1.1
    exact ⟨i,s,.inl ⟨rfl,v⟩⟩
  intro y z i _ _ _ h k
  rcases h with ⟨h,u⟩|⟨_,j,_,t,v⟩ <;> rcases k with ⟨e0,r⟩|⟨_,j',_,t',v'⟩
  · exact h.trans e0.symm
  · exact (u _ ((v' _).mpr (.inr rfl))).elim
  · exact (r _ ((v _).mpr (.inr rfl))).elim
  obtain rfl := M.same_pred v v'
  exact q.2.2 _ _ _ t t'

theorem Hered.of_sub (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (r : Head.Trans V t) (k : Injection V t w g) (u : Sub V x t) : Hered V w x := by
  obtain ⟨b,p⟩ := M.adjoin t x
  obtain ⟨f,l⟩ := k.add M n p
  refine ⟨b,f,?_,(p _).mpr (.inr rfl),l⟩
  intro y m z v
  apply (p _).mpr
  rcases (p _).mp m with h|rfl
  · exact .inl (r _ h _ v)
  exact .inl (u _ v)

theorem Hered.sub (p : Hered V w t) (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (s : Sub V x t) : Hered V w x := by
  obtain ⟨a,f,q,m,v⟩ := p
  exact Hered.of_sub M n q v (fun _ u => q _ m _ (s _ u))

theorem Hered.sum (p : Hered V w t) (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (s : SumOf V t x) : Hered V w x := by
  obtain ⟨a,f,q,m,v⟩ := p
  refine Hered.of_sub M n q v ?_
  intro z h
  obtain ⟨y,l,k⟩ := s.2 _ h
  exact q _ (q _ m _ l) _ k

theorem KP.double_counted (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (e : KDouble V z x y) : ∃g, Injection V z w g := by
  let H : Core V := ⟨M,w,n⟩
  let R := fun u i => (u=x ∧ i=H.num 0) ∨ (u=y ∧ i=H.num 1)
  have d : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R;kp_form
  suffices h : Nonempty (Labeling V z w) from h.elim fun h => h.pin M (M.omega_ord n)
  refine ⟨R,d,?_,?_⟩
  · intro u m
    rcases (e u).mp m with rfl|rfl
    · exact ⟨_,H.num_mem 0,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,H.num_mem 1,.inr ⟨rfl,rfl⟩⟩
  intro x y i _ _ _ u v
  rcases u with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases v with ⟨b,h⟩|⟨b,h⟩
  · exact a.trans b.symm
  · exact (Nat.zero_ne_one (H.num_inj h)).elim
  · exact (Nat.zero_ne_one (H.num_inj h.symm)).elim
  exact a.trans b.symm

#print axioms Hered.of_sub
end
end GapStudy.Separation
