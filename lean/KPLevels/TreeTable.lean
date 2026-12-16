import KPLevels.Spelling

/-! Take the union of a directed family indexed by internal
finite depths. Its graph is single-valued because two derivations
are already together at a common depth. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem KP.directed (M : KP V) [Nonempty U] (l : Head.Omega V w) (P : Process V)
    (d : E1 V {id} P.ok) (e : ∀x y, P.next x y → Sub V x y) :
    ∃ u, (∃x, Mem V x u) ∧ (∀x, Mem V x u → P.ok x) ∧
      (∀ x, Mem V x u → ∃ y, Mem V y u ∧ P.next x y) ∧
      ∀ x y, Mem V x u → Mem V y u → ∃z, Mem V z u ∧ Sub V x z ∧ Sub V y z := by
  obtain ⟨u,k⟩ := M.image (P.positive M d w) (P.total M l) (P.single M l)
  refine ⟨u,?_,?_,?_,?_⟩
  · obtain ⟨z,t,_⟩ := l.1.1
    obtain ⟨x,r⟩ := P.total M l z t
    exact ⟨_,(k _).mpr ⟨_,t,r⟩⟩
  · intro x h
    obtain ⟨n,m,v⟩ := (k _).mp h
    exact v.ok m
  · intro x h
    obtain ⟨n,m,v⟩ := (k _).mp h
    obtain ⟨j,t,s⟩ := l.1.2 _ m
    obtain ⟨y,r⟩ := P.total M l j t
    exact ⟨_,(k _).mpr ⟨_,t,r⟩,v.step M l m s r⟩
  intro x y a b
  obtain ⟨i,m,p⟩ := (k _).mp a
  obtain ⟨j,n,q⟩ := (k _).mp b
  rcases Process.upper M l e m p n q with h|h
  · exact ⟨y,b,h,fun _ t => t⟩
  exact ⟨x,a,fun _ t => t,h⟩

structure TreeTable (T : Packing V a) (F : Tape V c) (h : U) : Prop where
  consistent : Consistent T F h
  full : ∀ i, Mem V i a → ∀ z, Mem V z c → Spells T F h i z → Graph.Entry V h i z

theorem Spells.early {T : Packing V a} {F : Tape V c} (p : Spells T F h i z)
    (e : ∀x, Mem V x h ↔ ∃y, Mem V y b ∧ Mem V x y)
    (ne : ∃x, Mem V x b)
    (up : ∀ x y, Mem V x b → Mem V y b → ∃t, Mem V t b ∧ Sub V x t ∧ Sub V y t) :
    ∃u, Mem V u b ∧ Spells T F u i z := by
  rcases p with p|⟨r,r0,s,s0,t,t0,k,x,x0,⟨a1,l1,f1⟩,y,y0,⟨a2,l2,f2⟩,w,w0,⟨a3,l3,f3⟩,v⟩
  · obtain ⟨x,m⟩ := ne
    exact ⟨x,m,.inl p⟩
  obtain ⟨u1,b1,m1⟩ := (e _).mp l1
  obtain ⟨u2,b2,m2⟩ := (e _).mp l2
  obtain ⟨u3,b3,m3⟩ := (e _).mp l3
  obtain ⟨u4,b4,d1,d2⟩ := up _ _ b1 b2
  obtain ⟨u5,b5,d4,d3⟩ := up _ _ b4 b3
  exact ⟨u5,b5,.inr ⟨r,r0,s,s0,t,t0,k,x,x0,⟨_,d4 _ (d1 _ m1),f1⟩,
    y,y0,⟨_,d4 _ (d2 _ m2),f2⟩,w,w0,⟨_,d3 _ m3,f3⟩,v⟩⟩

theorem Tape.tree (F : Tape V c) (H : Core V) [Nonempty U] (T : Packing V a) :
    ∃h, TreeTable T F h := by
  let M := H.kp
  obtain ⟨b,k⟩ := M.product a c
  obtain ⟨z,e⟩ := M.empty
  have d : Def V {id} (Consistent T F) := check_Consistent T F ident
  let P : Process V := {
    ok := Consistent T F
    start := fun x => x=z
    next := Enlarge T F b
    initial := ⟨z,fun _ _ _ _ ⟨_,m,_⟩ => (e _ m).elim,rfl⟩
    first := fun _ _ _ p _ q => p.trans q.symm
    moves := fun x h =>
      let ⟨y,q⟩ := M.enlarge T F b x
      ⟨y,q.correct h,q⟩
    unique := fun _ _ _ _ _ p _ q => p.unique q M
    root := E1.bounded (Def.eq ident (.const _))
    rule := E1.bounded (check_Enlarge T F (.const _) (ident.fst _) (.snd _ _))
    check := A1.bounded d }
  obtain ⟨u,ne,j,next,up⟩ := M.directed H.least P (E1.bounded d) (fun _ _ p => p.1)
  obtain ⟨h,v⟩ := M.union u
  have sub (t) (m : Mem V t u) : Sub V t h := fun x l => (v _).mpr ⟨_,m,l⟩
  refine ⟨h,?_,?_⟩
  · rintro i m x n ⟨p,l,q⟩
    obtain ⟨r,r0,p0⟩ := (v p).mp l
    have h0 : Consistent T F r := j _ r0
    refine ⟨(h0 _ m _ n ⟨_,p0,q⟩).1.move (sub _ r0),?_⟩
    rintro y b0 ⟨w,w0,f⟩
    obtain ⟨s,s0,k0⟩ := (v w).mp w0
    obtain ⟨t,t0,l1,l2⟩ := up _ _ r0 s0
    have h1 : Consistent T F t := j _ t0
    exact (h1 _ m _ n ⟨_,l1 _ p0,q⟩).2 _ b0 ⟨_,l2 _ k0,f⟩
  intro i m x n f
  obtain ⟨r,r0,l⟩ := f.early v ne up
  obtain ⟨s,s0,k0⟩ := next _ r0
  have t : Enlarge T F b r s := k0
  have y := M.facts.pair_spec i x
  exact ⟨_,sub _ s0 _ (t.2.2 _ ((k _).mpr ⟨_,m,_,n,y⟩) ⟨_,m,_,n,y,l⟩),y⟩

theorem Resource.tree (R : Resource V c g) [Nonempty U] (T : Packing V a) :
    ∃h, TreeTable T R.tape h := R.tape.tree R.H T

#print axioms Tape.tree
#print axioms Resource.tree
end
end GapStudy.Separation
