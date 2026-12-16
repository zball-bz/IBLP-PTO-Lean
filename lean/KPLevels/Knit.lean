import KPLevels.AdjoinCount

/-! A countable family of hereditarily countable objects has a
single countable transitive cover. We collect named covers before
taking a union, so the simultaneous injections are themselves data
in the model. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def ShowsCover (V : Relation U) (w x t f : U) :=
  Head.Trans V t ∧ Mem V x t ∧ Fits V t w f

def Supplies (V : Relation U) (w x z : U) :=
  ∃ u, Mem V u z ∧ ∃t, Mem V t u ∧ ∃v, Mem V v z ∧ ∃f, Mem V f v ∧
    Graph.Pair V z t f ∧ ShowsCover V w x t f

def Carries (V : Relation U) (w b h x t f : U) :=
  ∃z, Mem V z b ∧ Graph.Entry V h x z ∧ Graph.Pair V z t f ∧ ShowsCover V w x t f

def United (V : Relation U) (w a b h m y : U) :=
  ∃x, Mem V x a ∧ ∃t, Mem V t m ∧ ∃f, Mem V f m ∧ Carries V w b h x t f ∧ Mem V y t

theorem check_ShowsCover [Nonempty U] (u : Term Γ f0) (v : Term Γ f1)
    (w : Term Γ f2) (t : Term Γ f3) :
    Def V Γ (fun z => ShowsCover V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold ShowsCover;kp_form

theorem check_Supplies [Nonempty U] (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Supplies V (f0 z) (f1 z) (f2 z)) := by unfold Supplies;kp_form

theorem check_Carries [Nonempty U] (v0 : Term Γ f0) (v1 : Term Γ f1)
    (v2 : Term Γ f2) (v3 : Term Γ f3) (v4 : Term Γ f4) (v5 : Term Γ f5) :
    Def V Γ (fun z => Carries V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  unfold Carries;kp_form

theorem check_United [Nonempty U] (v0 : Term Γ f0) (v1 : Term Γ f1)
    (v2 : Term Γ f2) (v3 : Term Γ f3) (v4 : Term Γ f4) (v5 : Term Γ f5) :
    Def V Γ (fun z => United V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z)) := by
  unfold United;kp_form

theorem Hered.supply (p : Hered V w x) (M : KP V) : ∃z, Supplies V w x z := by
  obtain ⟨t,f,r,m,v⟩ := p
  have e := M.facts.pair_spec t f
  obtain ⟨u,i,j⟩ := e.coords.mpr (.inl rfl)
  obtain ⟨a,l,k⟩ := e.coords.mpr (.inr rfl)
  exact ⟨_,u,i,t,j,a,l,f,k,e,r,m,v.fits⟩

structure Knitted (V : Relation U) (w a b h m d : U) : Prop where
  uniform : Uniform V a b h (Supplies V w)
  included : ∀x, Mem V x a → Mem V x d
  union : ∀y, Mem V y d ↔ United V w a b h m y

theorem KP.knit (M : KP V) [Nonempty U] (l : Constructible Truth.checks V)
    (p : ∀ x, Mem V x a → Hered V w x) : ∃b h m d, Knitted V w a b h m d := by
  obtain ⟨b,h,k⟩ := M.uniform l (a:=a) (R:=Supplies V w)
    (check_Supplies (.const _) (ident.fst id) (.snd _ _)) (fun _ q => (p _ q).supply M)
  obtain ⟨s,e⟩ := M.union b
  obtain ⟨m,u⟩ := M.union s
  obtain ⟨v,t⟩ := M.union m
  obtain ⟨d,i⟩ := M.separate v (P:=United V w a b h m)
    (check_United (.const _) (.const _) (.const _) (.const _) (.const _) ident)
  have y : ∀x, Mem V x d ↔ United V w a b h m x := by
    intro x
    refine (i _).trans (and_iff_right_of_imp ?_)
    rintro ⟨_,_,c,n,_,_,_,f⟩
    exact (t _).mpr ⟨c,n,f⟩
  refine ⟨b,h,m,d,k,?_,y⟩
  intro x n
  obtain ⟨z,g,j⟩ := k.1 _ n
  obtain ⟨_,_,a',a0,t,t0,v,v0,f,f0,r,q⟩ := k.2.2 _ _ j
  have t' := (u _).mpr ⟨_,(e _).mpr ⟨_,g,a0⟩,t0⟩
  have f' := (u _).mpr ⟨_,(e _).mpr ⟨_,g,v0⟩,f0⟩
  exact (y _).mpr ⟨x,n,t,t',f,f',⟨z,g,j,r,q⟩,q.2.1⟩

namespace Knitted
variable (K : Knitted V w a b h m d)
include K

theorem trans : Head.Trans V d := by
  intro y p z l
  obtain ⟨x,n,t,u,f,v,⟨r,g,k,j,q⟩,e⟩ := (K.union _).mp p
  exact (K.union _).mpr ⟨x,n,t,u,f,v,⟨r,g,k,j,q⟩,q.1 _ e _ l⟩

theorem counted (M : KP V) [Nonempty U] (n : Head.Omega V w)
    (r : Injection V a w g) : ∃ f, Injection V d w f := by
  obtain ⟨C⟩ := M.codec n
  let R := fun y k => ∃x, Mem V x a ∧ ∃t, Mem V t m ∧ ∃f, Mem V f m ∧
    Carries V w b h x t f ∧ Mem V y t ∧ ∃i, Mem V i w ∧ ∃j, Mem V j w ∧
      C.atN k i j ∧ Graph.Entry V g x i ∧ Graph.Entry V f y j
  have test : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R;kp_form
  suffices u : Nonempty (Labeling V d w) from u.elim fun L => L.pin M (M.omega_ord n)
  refine ⟨R,test,?_,?_⟩
  · intro y p
    obtain ⟨x,x0,t,t0,f,f0,⟨s,s0,h0,e,v⟩,l⟩ := (K.union _).mp p
    obtain ⟨i,i0,u⟩ := r.1 _ x0
    obtain ⟨j,j0,z⟩ := v.2.2.1 _ l
    obtain ⟨k,q⟩ := C.all i0 j0
    exact ⟨k,(C.typed q).1,x,x0,t,t0,f,f0,⟨s,s0,h0,e,v⟩,l,i,i0,j,j0,q,u,z⟩
  rintro y y' k _ _ _ ⟨x,x0,t,_,f,_,⟨s,_,h0,e,v⟩,p,i,_,j,j0,a0,b0,c0⟩
    ⟨x',_,t',_,f',_,⟨s',_,h1,e',_⟩,p',i',_,j',_,a1,b1,c1⟩
  obtain ⟨rfl,rfl⟩ := C.one a0 a1
  obtain rfl := r.2.2 _ _ _ b0 b1
  obtain rfl := K.uniform.2.1 x0 h0 h1
  obtain ⟨rfl,rfl⟩ := e.injective e'
  exact v.2.2.2.2 _ j0 _ p _ p' c0 c1
end Knitted

theorem KP.hereditary (M : KP V) [Nonempty U] (l : Constructible Truth.checks V)
    (n : Head.Omega V w) (q : Injection V a w g) (p : ∀ x, Mem V x a → Hered V w x) :
    Hered V w a := by
  obtain ⟨_,_,_,_,K⟩ := M.knit l p
  obtain ⟨_,t⟩ := K.counted M n q
  exact Hered.of_sub M n K.trans t K.included

#print axioms KP.hereditary
end
end GapStudy.Separation
