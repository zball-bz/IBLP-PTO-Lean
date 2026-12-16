import KPLevels.Least

/-! At a successor depth, compare generated values by the
lexicographically least triple of their generators. These are
internal triples. Minimum arguments never run over all external
subsets of a nonstandard domain. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Lex3 (V : Relation U) (s r x y t u v : U) :=
  Graph.Entry V s r t ∧ (r=t → Graph.Entry V s x u ∧ (x=u → Graph.Entry V s y v))

theorem check_Lex3 (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2)
    (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) (a6 : Term Γ f6) :
    Def V Γ (fun z => Lex3 V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z) (f6 z)) := by
  unfold Lex3;kp_form

def Key (V : Relation U) (c g s r x y z : U) :=
  Present V c s r ∧ Present V c s x ∧ Present V c s y ∧ Mem V z c ∧ Call V c g r x y z

theorem check_Key [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2)
    (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) (a6 : Term Γ f6) :
    Def V Γ (fun z => Key V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z) (f6 z)) := by
  unfold Key;kp_form

theorem Key.compare (p : Key V c g s r x y z) (q : Key V c g s t u v a)
    (R : Resource V c g) (d : Chooses V c s) (l : Lex3 V s r x y t u v)
    (m : Lex3 V s t u v r x y) : z=a := by
  have e := d.1 _ p.1.1 _ q.1.1 l.1 m.1
  have f := d.1 _ p.2.1.1 _ q.2.1.1 (l.2 e).1 (m.2 e.symm).1
  have h := d.1 _ p.2.2.1.1 _ q.2.2.1.1 ((l.2 e).2 f) ((m.2 e.symm).2 f.symm)
  subst t u v
  exact R.single p.2.2.2.2 q.2.2.2.2 p.2.2.2.1 q.2.2.2.1

def Win (V : Relation U) (c g s z w : U) :=
  ∃ r, Mem V r c ∧ ∃ x, Mem V x c ∧ ∃ y, Mem V y c ∧ Key V c g s r x y z ∧
    ∀ t, Mem V t c → ∀ u, Mem V u c → ∀ v, Mem V v c →
      Key V c g s t u v w → Lex3 V s r x y t u v

theorem check_Win [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2)
    (a3 : Term Γ f3) (a4 : Term Γ f4) :
    Def V Γ (fun z => Win V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold Win;kp_form

theorem Win.same (R : Resource V c g) (d : Chooses V c s)
    (p : Win V c g s z w) (q : Win V c g s w z) : z=w := by
  obtain ⟨r,r0,x,x0,y,y0,a,b⟩ := p
  obtain ⟨t,t0,u,u0,v,v0,k,l⟩ := q
  exact a.compare k R d (b _ t0 _ u0 _ v0 k) (l _ r0 _ x0 _ y0 a)

def Source (V : Relation U) (c g s b r x y : U) :=
  ∃z, Mem V z b ∧ Key V c g s r x y z

theorem check_Source [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2)
    (a3 : Term Γ f3) (a4 : Term Γ f4) (a5 : Term Γ f5) (a6 : Term Γ f6) :
    Def V Γ (fun z => Source V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z) (f6 z)) := by
  unfold Source;kp_form

theorem Chooses.source (d : Chooses V c s) (M : KP V) [Nonempty U]
    (h : ∃ r x y, Source V c g s b r x y) :
    ∃ z, Mem V z b ∧ Mem V z c ∧ ∀ w, Mem V w b → Win V c g s z w := by
  obtain ⟨r,x,y,z,m,k⟩ := h
  let P := fun r => ∃x, Mem V x c ∧ ∃y, Mem V y c ∧ Source V c g s b r x y
  have h₀ : Def V {id} P := by unfold P;kp_form
  obtain ⟨a,a0,⟨x',_,y',_,z',m',k'⟩,first⟩ := d.minimal M h₀
    ⟨r,k.1,x,k.2.1.1,y,k.2.2.1.1,z,m,k⟩
  let Q := fun x => ∃y, Mem V y c ∧ Source V c g s b a x y
  have h₁ : Def V {id} Q := by unfold Q;kp_form
  obtain ⟨u,u0,⟨y'',_,z'',m'',k''⟩,second⟩ := d.minimal M h₁
    ⟨x',k'.2.1,y',k'.2.2.1.1,z',m',k'⟩
  have h₂ : Def V {id} (fun y => Source V c g s b a u y) := by kp_form
  obtain ⟨v,v0,⟨p,l,f⟩,last⟩ := d.minimal M h₂ ⟨y'',k''.2.2.1,z'',m'',k''⟩
  refine ⟨p,l,f.2.2.2.1,fun w w0 => ⟨a,a0.1,u,u0.1,v,v0.1,f,?_⟩⟩
  intro t _ j j0 i i0 key
  refine ⟨first _ key.1 ⟨_,j0,_,i0,_,w0,key⟩,?_⟩
  rintro rfl
  refine ⟨second _ key.2.1 ⟨_,i0,_,w0,key⟩,?_⟩
  rintro rfl
  exact last _ key.2.2.1 ⟨_,w0,key⟩

#print axioms Chooses.source
end
end GapStudy.Separation
