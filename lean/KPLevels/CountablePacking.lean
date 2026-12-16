import KPLevels.SmallHistory

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem Injection.widen (p : Injection V x a f) (q : Sub V a b) : Injection V x b f := by
  refine ⟨?_,p.2⟩
  intro t m
  obtain ⟨i,n,e⟩ := p.1 _ m
  exact ⟨_,q _ n,e⟩

theorem KP.countable_packing (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (l : Sub V w a) (q : Injection V a w f) : Nonempty (Packing V a) := by
  obtain ⟨C⟩ := M.numeric_packing n
  obtain ⟨b,p⟩ := M.product a a
  let R := fun x k => ∃u, Mem V u a ∧ ∃v, Mem V v a ∧ Graph.Pair V x u v ∧
    ∃i, Mem V i w ∧ ∃j, Mem V j w ∧ Digit C i j k ∧ Graph.Entry V f u i ∧ Graph.Entry V f v j
  have d : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R;kp_form
  have h : Nonempty (Labeling V b w) := by
    refine ⟨R,d,?_,?_⟩
    · intro x e
      obtain ⟨u,m,v,t,r⟩ := (p _).mp e
      obtain ⟨i,i0,i1⟩ := q.1 _ m
      obtain ⟨j,j0,j1⟩ := q.1 _ t
      obtain ⟨k,s⟩ := C.digit M i0 j0
      exact ⟨k,s.2.2.1,u,m,v,t,r,i,i0,j,j0,s,i1,j1⟩
    rintro x y k _ _ _ ⟨u,_,v,_,r,i,_,j,_,e,i1,j1⟩ ⟨u',_,v',_,s,i',_,j',_,t,i2,j2⟩
    obtain ⟨rfl,rfl⟩ := e.keys t
    obtain rfl := q.2.2 _ _ _ i1 i2
    obtain rfl := q.2.2 _ _ _ j1 j2
    exact (M.facts.pair_eq r).trans (M.facts.pair_eq s).symm
  obtain ⟨L⟩ := h
  obtain ⟨g,r⟩ := L.pin M (M.omega_ord n)
  exact ⟨b,g,p,r.widen l,C.leaf,C.node,l _ C.left,l _ C.right,C.diff⟩

theorem KP.ceiling (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (l : Head.Ord V i) (q : Injection V i w f) :
    ∃a g, (a=w ∨ a=i) ∧ Sub V w a ∧ Sub V i a ∧ Injection V a w g ∧ Nonempty (Packing V a) := by
  have w0 := M.omega_ord n
  have k : ∃a g, (a=w ∨ a=i) ∧ Sub V w a ∧ Sub V i a ∧ Injection V a w g := by
    by_cases e : Sub V i w
    · obtain ⟨g,p⟩ := M.identity_injection (a:=w) (b:=w) fun _ t => t
      exact ⟨_,g,.inl rfl,fun _ t => t,e,p⟩
    have m : Mem V w i :=
      ((M.compare l w0).resolve_left (fun z => e (w0.1 _ z))).resolve_left
        (fun v => e (fun _ u => v ▸ u))
    exact ⟨_,f,.inr rfl,l.1 _ m,fun _ t => t,q⟩
  obtain ⟨a,g,c,u,p,r⟩ := k
  exact ⟨_,_,c,u,p,r,M.countable_packing n u r⟩

#print axioms KP.ceiling
end
end GapStudy.Separation
