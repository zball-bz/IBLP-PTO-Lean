import KPSep.Dichotomy

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-! The two common first-uncountable conventions agree internally.
No enumeration of all countable ordinals is postulated. -/
def FirstUncountable (V : Relation U) (a w : U) :=
  Head.Ord V a ∧ Larger V a w ∧ ∀ i, Mem V i a → ∃g, Injection V i w g

def Small (V : Relation U) (i w : U) :=
  Zero V i ∨ ∃g, Graph.Surj V g w i

def LeastUncountable (V : Relation U) (a w : U) :=
  Head.Ord V a ∧ ¬Small V a w ∧ ∀ i, Mem V i a → Small V i w

namespace KP
variable [Nonempty U] (M : KP V)
include M

theorem clean (a b g : U) :
    ∃ f, Graph.Clean V f a ∧ ∀ x y, Graph.Entry V f x y ↔
      Mem V x a ∧ Mem V y b ∧ Graph.Entry V g x y := by
  obtain ⟨f,k⟩ := M.separate g (P:=fun p =>
    ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V p x y) (by kp_form)
  refine ⟨f,?_,fun x y => ?_⟩
  · intro p t
    obtain ⟨x,l,y,_,e⟩ := ((k p).mp t).2
    exact ⟨x,y,l,e⟩
  constructor
  · rintro ⟨p,l,e⟩
    obtain ⟨r,u,i,v,h⟩ := ((k _).mp l).2
    obtain ⟨rfl,rfl⟩ := e.injective h
    exact ⟨u,v,p,((k _).mp l).1,e⟩
  rintro ⟨u,v,p,l,e⟩
  exact ⟨p,(k p).mpr ⟨l,x,u,y,v,e⟩,e⟩

theorem surject (k : Injection V a w g) (d : Mem V z a) : ∃f, Graph.Surj V f w a := by
  let Q := fun i x => Graph.Entry V g x i ∨ x=z ∧ ∀ y, Mem V y a → ¬Graph.Entry V g y i
  have q : Def V (up {id} id) (fun y : U × U => Q y.1 y.2) := by unfold Q;kp_form
  obtain ⟨r,u⟩ := M.relation w a (D1.bounded q)
  obtain ⟨f,t,e⟩ := M.clean w a r
  have h (i x) : Graph.Entry V f i x ↔ Mem V i w ∧ Mem V x a ∧ Q i x := by
    rw [e,u];tauto
  refine ⟨f,⟨t,?_⟩,?_⟩
  · intro i l
    by_cases m : ∃ x, Mem V x a ∧ Graph.Entry V g x i
    · obtain ⟨x,b,p⟩ := m
      refine ⟨x,(h _ _).mpr ⟨l,b,.inl p⟩,?_⟩
      intro y v
      exact k.2.2 _ _ _ (((h _ _).mp v).2.2.resolve_right (fun a => a.2 x b p)) p
    push Not at m
    refine ⟨z,(h _ _).mpr ⟨l,d,.inr ⟨rfl,m⟩⟩,?_⟩
    intro y v
    obtain ⟨_,u,p⟩ := (h _ _).mp v
    exact (p.resolve_left (m _ u)).1
  intro y
  constructor
  · intro v
    obtain ⟨i,l,p⟩ := k.1 _ v
    exact ⟨i,(h _ _).mpr ⟨l,v,.inl p⟩⟩
  rintro ⟨i,p⟩
  exact ((h _ _).mp p).2.1

theorem least_representative (l : Head.Ord V w) (t : Graph.Surj V g w a) :
    ∃ f, Injection V a w f := by
  let Q := fun x i => Mem V i w ∧ Graph.Entry V g i x ∧
    ∀ j, Mem V j i → ¬Graph.Entry V g j x
  have r : Def V (up {id} id) (fun z : U × U => Q z.1 z.2) := by unfold Q;kp_form
  apply M.inject (E1.bounded r)
  · intro x u
    obtain ⟨_,j,p,q⟩ := (t.2 _).mp u
    obtain ⟨i,y,w0,e⟩ := t.1.1 j p
    obtain ⟨rfl,rfl⟩ := q.injective e
    obtain ⟨b,⟨m,v⟩,f⟩ := M.minimal (P:=fun i => Mem V i w ∧ Graph.Entry V g i x)
      (.small ((Def.mem ident (.const _)).and (Def.entry (.const _) ident (.const _))))
      ⟨_,w0,j,p,q⟩
    exact ⟨b,m,v,fun _ u z => f _ u ⟨l.1 _ m _ u,z⟩⟩
  · rintro x _ i j ⟨a,b,c⟩ ⟨m,p,q⟩
    rcases M.compare (PairLex.member_ord l a) (PairLex.member_ord l m) with h|h|h
    · exact (q _ h b).elim
    · exact h
    exact (c _ h p).elim
  · exact fun _ _ _ t => t.1
  intro x y i _ _ p q
  obtain ⟨_,_,m⟩ := t.1.2 i p.1
  exact (m _ p.2.1).trans (m _ q.2.1).symm

theorem small_iff (l : Head.Ord V w) (a : U) :
    Small V a w ↔ ∃g, Injection V a w g := by
  constructor
  · rintro (z|⟨g,p⟩)
    · obtain ⟨s,f⟩ := M.empty
      exact ⟨s,fun _ e => (z _ e).elim,fun _ e => (z _ e).elim,
        by rintro _ _ _ ⟨_,m,_⟩;exact (f _ m).elim⟩
    exact M.least_representative l p
  rintro ⟨g,p⟩
  by_cases e : Zero V a
  · exact .inl e
  unfold Zero at e
  push Not at e
  obtain ⟨z,m⟩ := e
  exact .inr (M.surject p m)

theorem w1_iff (h : Head.Omega V w) (a : U) :
    LeastUncountable V a w ↔ FirstUncountable V a w := by
  simp only [LeastUncountable,FirstUncountable,Larger,M.small_iff (M.omega_ord h)]

#print axioms w1_iff
end KP

end
end GapStudy.Separation
