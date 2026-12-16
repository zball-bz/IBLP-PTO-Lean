import KPLevels.Packing

/-! A branch code reads three earlier code values and combines
them by the verified generator. A leaf reads a smaller ordinal.
Previous tables retain all their entries. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure Tape (V : Relation U) (c : U) where
  run : U → U → U → U → Prop
  test : ∀ {X : Type} {Γ : Set (X → U)} {f0 f1 f2 f3 : X → U},
    Term Γ f0 → Term Γ f1 → Term Γ f2 → Term Γ f3 →
    Def V Γ (fun z => run (f0 z) (f1 z) (f2 z) (f3 z))
  single : ∀ ⦃r x y z t⦄, run r x y z → run r x y t → Mem V z c → Mem V t c → z=t

theorem check_run (F : Tape V c) (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (x : Term Γ f3) :
    Def V Γ (fun z => F.run (f0 z) (f1 z) (f2 z) (f3 z)) := F.test u v w x

def Resource.tape [Nonempty U] (R : Resource V c g) : Tape V c where
  run := Call V c g
  test := check_Call (.const _) (.const _)
  single := fun _ _ _ _ _ => R.single

def Spells (T : Packing V a) (F : Tape V c) (h n z : U) :=
  Digit T T.leaf z n ∨
  ∃i, Mem V i a ∧ ∃j, Mem V j a ∧ ∃k, Mem V k a ∧ Branch T i j k n ∧
    ∃r, Mem V r c ∧ Graph.Entry V h i r ∧
    ∃x, Mem V x c ∧ Graph.Entry V h j x ∧ ∃y, Mem V y c ∧
      Graph.Entry V h k y ∧ F.run r x y z

def Consistent (T : Packing V a) (F : Tape V c) (h : U) :=
  ∀ i, Mem V i a → ∀ z, Mem V z c → Graph.Entry V h i z →
    Spells T F h i z ∧ ∀ y, Mem V y c → Graph.Entry V h i y → y=z

def Sign (T : Packing V a) (F : Tape V c) (h p : U) :=
  ∃i, Mem V i a ∧ ∃z, Mem V z c ∧ Graph.Pair V p i z ∧ Spells T F h i z

def Enlarge (T : Packing V a) (F : Tape V c) (b h f : U) :=
  Sub V h f ∧ (∀p, Mem V p f → Mem V p h ∨ (Mem V p b ∧ Sign T F h p)) ∧
    ∀p, Mem V p b → Sign T F h p → Mem V p f

theorem check_Spells [Nonempty U] (T : Packing V a) (F : Tape V c)
    (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2) :
    Def V Γ (fun z => Spells T F (f0 z) (f1 z) (f2 z)) := by unfold Spells;kp_form

theorem check_Consistent [Nonempty U] (T : Packing V a) (F : Tape V c)
    (a0 : Term Γ f0) :
    Def V Γ (fun z => Consistent T F (f0 z)) := by unfold Consistent;kp_form

theorem check_Sign [Nonempty U] (T : Packing V a) (F : Tape V c)
    (a0 : Term Γ f0) (a1 : Term Γ f1) :
    Def V Γ (fun z => Sign T F (f0 z) (f1 z)) := by unfold Sign;kp_form

theorem check_Enlarge [Nonempty U] (T : Packing V a) (F : Tape V c)
    (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2) :
    Def V Γ (fun z => Enlarge T F (f0 z) (f1 z) (f2 z)) := by unfold Enlarge;kp_form

variable {T : Packing V a} {F : Tape V c}

theorem Sub.move (l : Sub V h f) (p : Graph.Entry V h i x) : Graph.Entry V f i x :=
  let ⟨u,m,t⟩ := p; ⟨u,l _ m,t⟩

theorem Spells.move (p : Spells T F h i z) (l : Sub V h f) : Spells T F f i z := by
  rcases p with p|⟨i,i0,j,j0,k,k0,q,r,r0,d,x,x0,u,y,y0,v,e⟩
  · exact .inl p
  exact .inr ⟨i,i0,j,j0,k,k0,q,r,r0,l.move d,x,x0,l.move u,y,y0,l.move v,e⟩

theorem Spells.eq (p : Spells T F h n z) (q : Spells T F h n t)
    (d : Consistent T F h) (m : Mem V z c) (l : Mem V t c) : z=t := by
  rcases p with p|⟨i,i0,j,j0,k,k0,w,r,r0,f,x,x0,u,y,y0,v,e⟩
  · rcases q with q|⟨_,_,_,_,_,_,s,_⟩
    · exact (p.keys q).2
    exact (s.distinct p).elim
  rcases q with q|⟨i',_,j',_,k',_,w',r',r0',f',x',x0',u',y',y0',v',e'⟩
  · exact (w.distinct q).elim
  obtain ⟨rfl,rfl,rfl⟩ := w.keys w'
  obtain rfl := (d _ i0 _ r0 f).2 _ r0' f'
  obtain rfl := (d _ j0 _ x0 u).2 _ x0' u'
  obtain rfl := (d _ k0 _ y0 v).2 _ y0' v'
  exact F.single e e' m l

theorem Enlarge.origin (q : Enlarge T F b h f) (d : Consistent T F h)
    (m : Mem V i a) (n : Mem V z c) (e : Graph.Entry V f i z) : Spells T F h i z := by
  obtain ⟨p,t,u⟩ := e
  rcases q.2.1 _ t with v|⟨_,x,_,y,_,r,l⟩
  · exact (d _ m _ n ⟨_,v,u⟩).1
  obtain ⟨rfl,rfl⟩ := u.injective r
  exact l

theorem Enlarge.correct (q : Enlarge T F b h f) 
    (d : Consistent T F h) : Consistent T F f :=
  fun _ m _ n p => ⟨(q.origin d m n p).move q.1,fun _ l r =>
    (q.origin d m l r).eq (q.origin d m n p) d l n⟩

theorem Enlarge.exactly (q : Enlarge T F b h f) (p : U) :
    Mem V p f ↔ Mem V p h ∨ (Mem V p b ∧ Sign T F h p) :=
  ⟨q.2.1 _,fun l => l.elim (q.1 _) (fun r => q.2.2 _ r.1 r.2)⟩

theorem Enlarge.unique (q : Enlarge T F b h f) (e : Enlarge T F b h t) (M : KP V) : f=t :=
  M.facts.ext _ _ fun p => (q.exactly p).trans (e.exactly p).symm

theorem KP.enlarge (M : KP V) [Nonempty U] (T : Packing V a) (F : Tape V c) (b h : U) :
    ∃f, Enlarge T F b h f := by
  obtain ⟨d,t⟩ := M.separate b (P:=fun p => Sign T F h p) (by kp_form)
  obtain ⟨f,l⟩ := M.merge h d
  have e (p) := (l p).trans (or_congr Iff.rfl (t p))
  exact ⟨f,fun p m => (e p).mpr (.inl m),fun p => (e p).mp,
    fun p m n => (e p).mpr (.inr ⟨m,n⟩)⟩

#print axioms Enlarge.correct
#print axioms KP.enlarge
end
end GapStudy.Separation
