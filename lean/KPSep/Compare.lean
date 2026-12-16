import KPSep.Ordinal

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


namespace KP
variable (M : KP V)
include M

theorem asymmetric (h : Mem V x y) : ¬Mem V y x := by
  obtain ⟨a,d⟩ := M.facts.double x y
  have u := (d x).mpr (.inl rfl)
  have v := (d y).mpr (.inr rfl)
  obtain ⟨z,k,e⟩ := M.facts.regular a ⟨_,u⟩
  rcases (d z).mp k with rfl|rfl
  · exact fun m => e _ m v
  exact (e _ h u).elim

theorem missing (o : Head.Ord V a) (h : ¬ Sub V a b) :
    ∃ x, Mem V x a ∧ ¬Mem V x b ∧ Sub V x b := by
  unfold Sub at h
  push Not at h
  obtain ⟨x,⟨t,u⟩,k⟩ := M.minimal (P:=fun x => Mem V x a ∧ ¬Mem V x b)
    (.small ((Def.mem ident (.const _)).and (Def.mem ident (.const _)).neg)) h
  exact ⟨x,t,u,fun y l => of_not_not (fun v => k y l ⟨o.1 _ t _ l,v⟩)⟩

theorem compare [Nonempty U] (p : Head.Ord V a) (q : Head.Ord V b) :
    Mem V a b ∨ a=b ∨ Mem V b a := by
  let F := fun a => Head.Ord V a → ∀ b, Head.Ord V b → Mem V a b ∨ a=b ∨ Mem V b a
  have d : FO V {id} F := by
    refine FO.imp (.small (check_Ord ident)) (FO.all (B:=fun z : U × U =>
      Head.Ord V z.2 → Mem V z.1 z.2 ∨ z.1=z.2 ∨ Mem V z.2 z.1) (.small ?_))
    kp_form
  suffices t : ∀ a, F a from t _ p _ q
  refine M.induction d ?_
  intro a ih o b r
  by_cases e : Sub V a b
  · by_cases f : Sub V b a
    · exact .inr (.inl (M.facts.ext _ _ fun _ => ⟨e _,f _⟩))
    obtain ⟨z,l,n,t⟩ := M.missing r f
    have y : a=z := by
      refine M.facts.ext _ _ fun k => ⟨?_,t _⟩
      intro u
      rcases ih _ u (PairLex.member_ord o u) _ (PairLex.member_ord r l) with w|w|w
      · exact w
      · exact (n (w ▸ u)).elim
      exact (n (o.1 _ u _ w)).elim
    exact .inl (y.symm ▸ l)
  obtain ⟨z,l,n,t⟩ := M.missing o e
  have y : b=z := by
    refine M.facts.ext _ _ fun k => ⟨?_,t _⟩
    intro u
    rcases ih _ l (PairLex.member_ord o l) _ (PairLex.member_ord r u) with s|s|s
    · exact (n (r.1 _ u _ s)).elim
    · exact (n (s.symm ▸ u)).elim
    exact s
  exact .inr (.inr (y.symm ▸ l))

theorem below [Nonempty U] (p : Head.Ord V a) (q : Head.Ord V b)
    (s : Sub V a b) (e : a≠b) : Mem V a b :=
  (M.compare p q).resolve_right fun t => M.no_self _ (s _ (t.resolve_left e))

theorem least [Nonempty U] {P : U → Prop} (f : FO V {id} P) (h : ∃x, Head.Ord V x ∧ P x) :
    ∃x, Head.Ord V x ∧ P x ∧ ∀y, Mem V y x → ¬P y := by
  obtain ⟨x,⟨o,t⟩,l⟩ := M.minimal ((FO.small (check_Ord ident)).both f) h
  exact ⟨x,o,t,fun y m q => l y m ⟨PairLex.member_ord o m,q⟩⟩

#print axioms compare
#print axioms least
end KP

end
end GapStudy.Separation
