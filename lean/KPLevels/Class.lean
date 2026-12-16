import KPLevels.Cumulative

/-! The actual inner constructible class. The class is defined
by a set-sized certificate. Each ordinal, each level, and every
member of a level belongs to it. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Parse Formula

def InL (V : Relation U) (x : U) := ∃i a, RealLevel V i a ∧ Mem V x a
abbrev Obj (V : Relation U) := {x : U // InL V x}
def inL (V : Relation U) (r : ℕ) (x y : Obj V) := V r x.val y.val

theorem Core.read_L (H : Core V) [Nonempty U] (p : Term Γ f0) :
    E1 V Γ (fun z => InL V (f0 z)) := by
  unfold InL
  refine E1.exists' H.kp (E1.exists' H.kp ?_)
  exact E1.and H.kp (H.real_level.read ((Term.snd _ _).fst id) (.snd _ _))
    (E1.bounded (Def.mem ((p.fst id).fst id) (.snd _ _)))

theorem RealLevel.inside (l : RealLevel V i a) (p : Mem V x a) : InL V x :=
  ⟨_,_,l,p⟩

theorem RealLevel.isL (l : RealLevel V i a) (M : KP V) [Nonempty U] : InL V a := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨_,_,_,r,k⟩ := l.succ M
  exact r.inside (k.level H)

theorem InL.down (l : InL V x) (M : KP V) [Nonempty U] (v : Mem V y x) : InL V y := by
  obtain ⟨_,_,p,m⟩ := l
  exact p.inside ((p.cumulative M).1 _ m _ v)

theorem KP.inL_ord (M : KP V) [Nonempty U] (o : Head.Ord V i) : InL V i := by
  obtain ⟨j,h⟩ := M.successor i
  obtain ⟨_,p,_⟩ := M.layers (KP.succ_ord o h)
  exact p.inside ((p.cumulative M).2 _ ((h _).mpr (.inr rfl)))

theorem RealLevel.le (m : RealLevel V i a) (M : KP V) [Nonempty U]
    (n : RealLevel V j b) (e : Upto V j i) : Sub V a b := by
  rcases e with r|rfl
  · exact m.sub M n r
  obtain ⟨_,_,k⟩ := M.layers m.ord
  obtain rfl := (k _ m).trans (k _ n).symm
  exact fun _ h => h

theorem RealLevel.common (m : RealLevel V i a) (M : KP V) [Nonempty U]
    (n : RealLevel V j b) :
    ∃u d, RealLevel V u d ∧ Sub V a d ∧ Sub V b d := by
  rcases M.compare m.ord n.ord with l|l|l
  · exact ⟨_,_,n,m.sub M n l,fun _ h => h⟩
  · exact ⟨_,_,n,m.le M n (.inr l),fun _ h => h⟩
  exact ⟨_,_,m,fun _ h => h,n.sub M m l⟩

theorem InL.two (l : InL V x) (M : KP V) [Nonempty U] (k : InL V y) :
    ∃i a, RealLevel V i a ∧ Mem V x a ∧ Mem V y a := by
  obtain ⟨i,a,p,m⟩ := l
  obtain ⟨j,b,q,n⟩ := k
  obtain ⟨_,_,s,t,u⟩ := p.common M q
  exact ⟨_,_,s,t _ m,u _ n⟩

theorem InL.double (l : InL V x) (M : KP V) [Nonempty U] (k : InL V y) :
    ∃z, InL V z ∧ KDouble V z x y := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨i,a,p,m,n⟩ := l.two M k
  obtain ⟨_,_,_,r,s⟩ := p.succ M
  obtain ⟨z,v,t⟩ := (s.step H (p.cumulative M).1).double m n
  exact ⟨_,r.inside v,t⟩

theorem InL.sum (l : InL V x) (M : KP V) [Nonempty U] :
    ∃z, InL V z ∧ SumOf V x z := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨i,a,p,m⟩ := l
  have tr := (p.cumulative M).1
  obtain ⟨_,_,_,r,s⟩ := p.succ M
  have test : Matrix false (bounded 2 1 (bel 0 2)) := .bd _ _ (by decide) (.mem _ _)
  let τ : ℕ → Option (Inside V a) := fun i => if i=1 then some ⟨x,m⟩ else none
  obtain ⟨z,v,e⟩ := s.define H test τ
  have t (u) : Mem V u z ↔ ∃y, Mem V y x ∧ Mem V u y := by
    rw [e]
    simp (disch:=decide) only [EdgeCode.Sat,bounded,bel,Real,update_of_ne,update_self]
    constructor
    · rintro ⟨u,rfl,y,h,k⟩
      exact ⟨y.val,h,k⟩
    rintro ⟨y,h,k⟩
    exact ⟨⟨u,tr _ (tr _ m _ h) _ k⟩,rfl,⟨y,tr _ m _ h⟩,h,k⟩
  exact ⟨_,r.inside v,fun _ h _ k => (t _).mpr ⟨_,h,k⟩,fun _ => (t _).mp⟩

#print axioms Core.read_L
#print axioms InL.sum
end
end GapStudy.Separation
