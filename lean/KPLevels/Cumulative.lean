import KPLevels.Step

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Levels.History

theorem KP.intermediate (M : KP V) [Nonempty U] (o : Head.Ord V i)
    (e : ¬∃j, Levels.Before V j i) (l : Mem V k i) : ∃j, Mem V j i ∧ Mem V k j := by
  obtain ⟨j,p⟩ := M.successor k
  rcases M.lt_succ p (KP.succ_ord (PairLex.member_ord o l) p) o l with m|rfl
  · exact ⟨_,m,(p _).mpr (.inr rfl)⟩
  exact (e ⟨k,l,fun _ m => (p _).mp m⟩).elim

def Cumulative (V : Relation U) (g i a : U) :=
  Head.Trans V a ∧ Sub V i a ∧
    ∀j, Mem V j i → ∀b w s, Levels.Row V g j b w s → Sub V b a

def GoodHeight (V : Relation U) (g i : U) :=
  ∀a v t, Levels.Row V g i a v t → Cumulative V g i a

theorem fo_height_good [Nonempty U] (g : U) : FO V {id} (GoodHeight V g) := by
  unfold GoodHeight Cumulative
  apply foAll;apply foAll;apply foAll;apply FO.imp
  · apply fo_row <;> kp_form
  apply FO.both
  · apply FO.small;kp_form
  apply FO.both
  · apply FO.small;kp_form
  apply foAll;apply FO.imp
  · apply FO.small;kp_form
  apply foAll;apply foAll;apply foAll;apply FO.imp
  · apply fo_row <;> kp_form
  apply FO.small;kp_form

theorem Core.cumulative (H : Core V) [Nonempty U] (r : Runs V η g z) :
    ∀i, GoodHeight V g i := by
  refine H.kp.induction (fo_height_good _) ?_
  intro i ih a v t e
  obtain ⟨q,_,_,vac,lim,step⟩ := r.2.2.2.1 _ _ _ _ e
  have o := q.ord r.1
  by_cases empty : Levels.Vacant V i
  · exact ⟨fun _ m => (vac empty _ m).elim,fun _ m => (empty _ m).elim,
      fun _ m => (empty _ m).elim⟩
  by_cases next : ∃j, Levels.Before V j i
  · obtain ⟨j,h⟩ := next
    obtain ⟨b,w,s,p⟩ := r.2.2.1 _ (.inl (q.down r.1 h.1))
    have c := ih _ h.1 _ _ _ p
    have d := r.2.2.2.1 _ _ _ _ p
    have n : StepInto V b a := ⟨_,_,d.2.2.1,step j h _ _ _ p⟩
    have u := n.sub H c.1
    have m := n.ordinal H c.1 (PairLex.member_ord o h.1) c.2.1
      (H.kp.height r j _ _ _ p)
    refine ⟨n.trans H c.1,?_,?_⟩
    · intro x k
      exact (h.2 _ k).elim (fun t => u _ (c.2.1 _ t)) (fun e => e.symm ▸ m)
    intro k l B W S P
    rcases h.2 _ l with k0|rfl
    · exact fun _ z => u _ (c.2.2 _ k0 _ _ _ P _ z)
    obtain ⟨rfl,rfl,rfl⟩ := d.2.1 _ _ _ P
    exact u
  have l := lim ⟨empty,next⟩
  refine ⟨?_,?_,fun j m b w s p x k => (l _).mpr ⟨j,m,b,w,s,p,k⟩⟩
  · intro x m y k
    obtain ⟨j,u,b,w,s,p,t⟩ := (l _).mp m
    exact (l _).mpr ⟨j,u,b,w,s,p,(ih _ u _ _ _ p).1 _ t _ k⟩
  intro x m
  obtain ⟨j,h,k⟩ := H.kp.intermediate o next m
  obtain ⟨b,w,s,p⟩ := r.2.2.1 _ (.inl (q.down r.1 h))
  exact (l _).mpr ⟨j,h,b,w,s,p,(ih _ h _ _ _ p).2.1 _ k⟩

namespace RealLevel
variable (p0 : RealLevel V i a) (M : KP V) [Nonempty U]
include p0 M

theorem cumulative : Head.Trans V a ∧ Sub V i a := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨g,r⟩ := p0
  obtain ⟨_,_,q⟩ := r.2.2.2.2
  have e := H.cumulative r i _ _ _ q
  exact ⟨e.1,e.2.1⟩

theorem sub (q : RealLevel V j b) (e : Mem V i j) : Sub V a b := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨g,r⟩ := p0
  obtain ⟨h,s⟩ := q
  obtain ⟨_,_,l⟩ := s.2.2.2.2
  obtain ⟨_,_,d⟩ := r.2.2.2.2
  have v := kp_coherent H r s (i:=i) (.inr rfl) (.inl e)
  exact (H.cumulative s j _ _ _ l).2.2 i e _ _ _ ((v _ _ _).mp d)

theorem step (q : RealLevel V j b) (e : Check.Succ V i j) : StepInto V a b := by
  obtain ⟨H⟩ := M.with_omega
  obtain ⟨g,r⟩ := p0
  obtain ⟨h,s⟩ := q
  obtain ⟨_,_,l⟩ := s.2.2.2.2
  obtain ⟨v,t,d⟩ := r.2.2.2.2
  have k : Levels.Before V i j := ⟨(e _).mpr (.inr rfl),fun _ t => (e _).mp t⟩
  have m := kp_coherent H r s (i:=i) (.inr rfl) (.inl k.1)
  exact ⟨v,t,(r.2.2.2.1 _ _ _ _ d).2.2.1,(s.2.2.2.1 _ _ _ _ l).2.2.2.2.2 i k _ _ _
    ((m _ _ _).mp d)⟩

omit M [Nonempty U] in
theorem ord : Head.Ord V i := let ⟨_,r⟩ := p0; r.1

theorem succ : ∃j b, Check.Succ V i j ∧ RealLevel V j b ∧ StepInto V a b := by
  obtain ⟨j,k⟩ := M.successor i
  obtain ⟨b,h,_⟩ := M.layers (KP.succ_ord p0.ord k)
  exact ⟨j,b,k,h,p0.step M h k⟩

#print axioms cumulative
#print axioms sub
#print axioms step
end RealLevel
end
end GapStudy.Separation
