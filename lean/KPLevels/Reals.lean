import KPLevels.Early

/-! The power set of the internal natural object is a set in
KP + V=L + “a is the first uncountable ordinal”. All of its
members occur in the same actual constructible level L_a, and
there is a set injection of the entire family into a. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem FirstUncountable.limit (q : FirstUncountable V a w) (M : KP V) [Nonempty U]
    (l : Head.Omega V w) : ¬ Levels.Vacant V a ∧ ¬∃j, Levels.Before V j a := by
  refine ⟨fun e => e _ (q.omega M l),?_⟩
  rintro ⟨j,m,t⟩
  have u : Check.Succ V j a := by
    intro x
    exact ⟨t x,fun h => h.elim (q.1.1 _ m _) (fun p => p.symm ▸ m)⟩
  obtain ⟨g,k⟩ := q.2.2 _ m
  exact q.2.1 (k.more M l u)

theorem KP.reals_in_level (M : KP V) [Nonempty U] (l : Constructible Truth.checks V)
    (n : Head.Omega V w) (q : FirstUncountable V a w) (e : RealLevel V a z)
    (m : Sub V r w) : Mem V r z := by
  let H : Core V := ⟨M,w,n⟩
  obtain ⟨i,g,x,f,h,t,k⟩ := H.early_real l m
  obtain ⟨s,u⟩ := e
  obtain ⟨v,j,p⟩ := u.2.2.2.2
  have small := q.below M h.1 k
  obtain ⟨d,y,b⟩ := h.2.2.2.2
  have same := Levels.History.kp_coherent H h u (i:=i) (.inr rfl) (.inl small)
  have lim := (u.2.2.2.1 _ _ _ _ p).2.2.2.2.1
  exact (lim (q.limit M n) r).mpr ⟨i,small,x,d,y,(same _ _ _).mp b,t⟩

def AllReals (V : Relation U) (w d : U) := ∀x, Mem V x d ↔ Sub V x w

theorem Injection.restrict (h : Injection V z a f) (u : Sub V d z) :
    Injection V d a f :=
  ⟨fun _ k => h.1 _ (u _ k),fun _ k _ _ p q => h.2.1 (u _ k) p q,h.2.2⟩

theorem KP.reals (M : KP V) [Nonempty U] (l : Constructible Truth.checks V)
    (n : Head.Omega V w) (q : FirstUncountable V a w) :
    ∃ d f, AllReals V w d ∧ Injection V d a f := by
  obtain ⟨z,f,e,h⟩ := M.w1_level l n q
  obtain ⟨d,k⟩ := M.separate z (P:=fun x => Sub V x w) (by kp_form)
  exact ⟨d,f,fun x => (k x).trans (and_iff_right_of_imp (M.reals_in_level l n q e)),
    h.restrict (fun _ p => ((k _).mp p).1)⟩

#print axioms FirstUncountable.limit
#print axioms KP.reals_in_level
#print axioms KP.reals
end
end GapStudy.Separation
