import KPLevels.Multiply

/-! A graph through a limit with its terminal record removed is
an open graph at the same cutoff. Its terminal set is unchanged. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OmegaY.PTO.Gap.Thin.Bare

def OpenCut (V : Relation U) (g c h : U) :=
  ∀ z, Mem V z h ↔ Mem V z g ∧ ∃ i, Mem V i c ∧ Levels.Points V z i

theorem KP.open_cut (M : KP V) [Nonempty U] (g c : U) : ∃h, OpenCut V g c h := by
  apply M.separate (P:=fun z => ∃ i, Mem V i c ∧ Levels.Points V z i)
  unfold Levels.Points;kp_form

theorem OpenCut.same (s : OpenCut V g c h) (m : Mem V i c) :
    Levels.History.Same V g h i := by
  intro a v t
  constructor
  · rintro ⟨z,k,q⟩
    exact ⟨z,(s _).mpr ⟨k,_,m,q.points⟩,q⟩
  rintro ⟨z,k,q⟩
  exact ⟨z,((s _).mp k).1,q⟩

theorem OpenCut.strict (s : OpenCut V g c h) (r : Levels.History.Runs V c g z)
    (e : ¬ Levels.Vacant V c ∧ ¬∃j, Levels.Before V j c) : Strict V c h z := by
  have clean : ∀ y, Mem V y h → ∃ i a v t, Mem V i c ∧ Levels.Triple V y i a v t := by
    intro y m
    obtain ⟨l,j,k,p⟩ := (s _).mp m
    obtain ⟨i,b,v,t,_,q⟩ := r.2.1 _ l
    exact ⟨i,b,v,t,q.key p ▸ k,q⟩
  have pre {i a v t} (k : Levels.Row V h i a v t) : Mem V i c := by
    obtain ⟨y,p,n⟩ := k
    obtain ⟨_,_,_,_,u,w⟩ := clean _ p
    exact (w.unique n).1 ▸ u
  refine ⟨r.1,clean,?_,?_,?_⟩
  · intro i m
    obtain ⟨a,v,t,k⟩ := r.2.2.1 _ (.inl m)
    exact ⟨_,_,_,(s.same m _ _ _).mp k⟩
  · intro i a v t k
    have l := pre k
    have q := (s.same l _ _ _).mpr k
    exact Levels.History.check_move (r.2.2.2.1 _ _ _ _ q) (.inl l) fun _ p =>
      s.same (p.elim (r.1.1 _ l _) (fun v => v.symm ▸ l))
  obtain ⟨_,_,top⟩ := r.2.2.2.2
  have lim := (r.2.2.2.1 _ _ _ _ top).2.2.2.2.1 e
  intro x
  refine (lim x).trans ?_
  constructor
  · rintro ⟨i,l,a,v,t,p,n⟩
    exact ⟨i,a,v,t,(s.same l _ _ _).mp p,n⟩
  rintro ⟨i,a,v,t,p,n⟩
  exact ⟨i,pre p,a,v,t,(s.same (pre p) _ _ _).mpr p,n⟩

theorem FirstUncountable.higher (q : FirstUncountable V a w) (M : KP V) [Nonempty U]
    (l : Head.Omega V w) (k : Mem V x a) : ∃y, Mem V y a ∧ Mem V x y := by
  obtain ⟨y,t⟩ := M.successor x
  have m := M.lt_succ t (KP.succ_ord (PairLex.member_ord q.1 k) t) q.1 k
  rcases m with m|rfl
  · exact ⟨_,m,(t _).mpr (.inr rfl)⟩
  exact ((q.limit M l).2 ⟨x,k,fun _ u => (t _).mp u⟩).elim

theorem FirstUncountable.times_limit (q : FirstUncountable V a w) (M : KP V)
    [Nonempty U] (l : Head.Omega V w) (p : Index.Times V a b c) (s : Sub V a c) :
    ¬ Levels.Vacant V c ∧ ¬∃j, Levels.Before V j c := by
  refine ⟨fun e => e _ (s _ (q.omega M l)),?_⟩
  rintro ⟨j,m,r⟩
  obtain ⟨_,_,_,g,h,t,u,e⟩ := p
  obtain ⟨i,k,p,v,d⟩ := u _ m
  obtain ⟨i',k',z,pt,_,y⟩ := h _ v
  have same {p x y z u v w : U} (a : Index.Triple V p x y z)
      (b : Index.Triple V p u v w) : x=u ∧ y=v ∧ z=w := by
    obtain ⟨_,l,f⟩ := a
    obtain ⟨_,n,j⟩ := b
    obtain ⟨rfl,m⟩ := f.injective j
    exact ⟨(l.injective n).1,(l.injective n).2,m⟩
  obtain ⟨rfl,rfl,rfl⟩ := same d y
  have pt : Mem V i b ∧ Mem V k a := pt
  obtain ⟨k',m',f⟩ := q.higher M l pt.2
  obtain ⟨t',p',n,d'⟩ := t i k' ⟨pt.1,m'⟩
  have z := (e i k j ⟨p,v,d⟩ i k' t' ⟨p',n,d'⟩).2.mpr (.inr ⟨rfl,f⟩)
  obtain ⟨_,_,_,_,t0,e'⟩ := h _ n
  obtain ⟨rfl,rfl,rfl⟩ := same d' e'
  rcases r _ t0 with w|rfl
  · exact M.asymmetric z w
  exact M.no_self _ z

#print axioms OpenCut.strict
#print axioms FirstUncountable.times_limit
end
end GapStudy.Separation
