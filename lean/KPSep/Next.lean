import KPSep.Naturals

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Local natural-number facts for a possibly nonstandard set
structure. The only induction on its elements is internal. -/
def Upto (V : Relation U) (n i : U) := Mem V i n ∨ i=n

theorem check_Upto (i : Term Γ f) (j : Term Γ g) :
    Def V Γ (fun z => Upto V (f z) (g z)) := by unfold Upto;kp_form

theorem Upto.sub (o : Head.Ord V a) (h : Upto V a b) (e : Mem V x b) : Mem V x a :=
  h.elim (fun t => o.1 _ t _ e) (fun t => t ▸ e)

theorem Upto.next {i : U} (l : Check.Succ V n m) (v : Upto V n i) : Upto V m i :=
  .inl ((l _).mpr v)

namespace KP
variable (M : KP V)
include M

theorem zero_eq (e : Zero V x) (q : Zero V y) : x=y :=
  M.facts.ext _ _ fun _ => iff_of_false (e _) (q _)

theorem same_pred (f : Check.Succ V x z) (g : Check.Succ V y z) : x=y := by
  by_contra h
  exact M.asymmetric (((f y).mp ((g y).mpr (.inr rfl))).resolve_right (Ne.symm h))
    (((g x).mp ((f x).mpr (.inr rfl))).resolve_right h)

theorem same_succ (f : Check.Succ V x y) (g : Check.Succ V x z) : y=z :=
  M.facts.ext _ _ fun i => (f i).trans (g i).symm

theorem omega_next (l : Head.Omega V w) (s : Mem V n w) (g : Check.Succ V n m) :
    Mem V m w := by
  obtain ⟨y,t,h⟩ := l.1.2 _ s
  exact M.same_succ h g ▸ t

variable [Nonempty U]
theorem lt_succ (f : Check.Succ V x y) (t : Head.Ord V y) (b : Head.Ord V z)
    (l : Mem V x z) : Upto V z y := by
  rcases M.compare t b with h|h|h
  · exact .inl h
  · exact .inr h
  rcases (f z).mp h with h|rfl
  · exact (M.asymmetric l h).elim
  exact (M.no_self _ l).elim

theorem ord_zero (v : Zero V z) (p : Head.Ord V x) : Upto V x z :=
  (M.compare (Natural.zero v).1 p).imp_right fun h => h.resolve_right (v x)

omit [Nonempty U] in
theorem suc_not_upto (h : Check.Succ V x y) : ¬Upto V x y := by
  intro k
  have l := (h x).mpr (.inr rfl)
  rcases k with k|rfl
  · exact M.asymmetric l k
  exact M.no_self _ l

end KP

end
end GapStudy.Separation
