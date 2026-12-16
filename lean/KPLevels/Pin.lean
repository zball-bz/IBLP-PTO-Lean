import KPLevels.PairOrder

/-! A many-name presentation of a set over an ordinal gives
an actual injection after choosing the least name. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure Labeling (V : Relation U) (a w : U) where
  reads : U → U → Prop
  test : Def V (up {id} id) (fun z : U × U => reads z.1 z.2)
  gives : ∀x, Mem V x a → ∃i, Mem V i w ∧ reads x i
  single : ∀ ⦃x y i⦄, Mem V x a → Mem V y a → Mem V i w → reads x i → reads y i → x=y

namespace Labeling
variable (L : Labeling V a w) (M : KP V) [Nonempty U]

omit [Nonempty U] in
theorem read (u : Term Γ f0) (v : Term Γ f1) :
    Def V Γ (fun z => L.reads (f0 z) (f1 z)) := Stages.reindex L.test u v

include M L in
theorem pin (o : Head.Ord V w) : ∃f, Injection V a w f := by
  let P := fun x i => Mem V i w ∧ L.reads x i ∧ ∀j, Mem V j i → ¬L.reads x j
  have d : Def V (up {id} id) (fun z : U × U => P z.1 z.2) :=
    (Def.mem (.snd _ _) (.const _)).and ((L.read (ident.fst _) (.snd _ _)).and
      (dAll (.snd _ _) (L.read ((ident.fst id).fst id) (.snd _ _)).neg))
  apply M.inject (E1.bounded d)
  · intro x k
    obtain ⟨i,⟨t,u⟩,v⟩ := M.minimal (P:=fun i => Mem V i w ∧ L.reads x i)
      (.small ((Def.mem ident (.const w)).and (L.read (.const _) ident))) (L.gives x k)
    exact ⟨i,t,u,fun _ p q => v _ p ⟨o.1 _ t _ p,q⟩⟩
  · rintro x _ i j ⟨h,p,l⟩ ⟨k,q,r⟩
    rcases M.compare (PairLex.member_ord o h) (PairLex.member_ord o k) with b|b|b
    · exact (r _ b p).elim
    · exact b
    exact (l _ b q).elim
  · exact fun _ _ _ p => p.1
  exact fun _ _ _ x y p q => L.single x y p.1 p.2.1 q.2.1

end Labeling

def Shift (V : Relation U) (a w g x i : U) :=
  (x=a ∧ Zero V i) ∨
  Mem V x a ∧ ∃ j, Mem V j w ∧ Graph.Entry V g x j ∧ Check.Succ V j i

theorem check_Shift [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) (a4 : Term Γ f4) :
    Def V Γ (fun z => Shift V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold Shift;kp_form

theorem Injection.more [Nonempty U] (e : Injection V a w g) (M : KP V)
    (l : Head.Omega V w) (q : Check.Succ V a b) : ∃f, Injection V b w f := by
  have r : ∃L : Labeling V b w, L.reads=Shift V a w g := by
    refine ⟨⟨Shift V a w g,by kp_form,?_,?_⟩,rfl⟩
    · intro x m
      rcases (q x).mp m with n|rfl
      · obtain ⟨j,h,p⟩ := e.1 _ n
        obtain ⟨i,s,t⟩ := l.1.2 _ h
        exact ⟨i,s,.inr ⟨n,j,h,p,t⟩⟩
      obtain ⟨i,s,t⟩ := l.1.1
      exact ⟨i,s,.inl ⟨rfl,t⟩⟩
    intro x y i _ _ _ p k
    rcases p with ⟨h,u⟩|⟨_,j,_,t,v⟩ <;> rcases k with ⟨e0,r⟩|⟨_,j',_,t',v'⟩
    · exact h.trans e0.symm
    · exact (u _ ((v' _).mpr (.inr rfl))).elim
    · exact (r _ ((v _).mpr (.inr rfl))).elim
    obtain rfl := M.same_pred v v'
    exact e.2.2 _ _ _ t t'
  obtain ⟨L,_⟩ := r
  exact L.pin M (M.omega_ord l)

#print axioms Labeling.pin
#print axioms Injection.more
end
end GapStudy.Separation
