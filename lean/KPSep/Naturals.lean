import KPSep.Codes

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Obtain the natural numbers as a set and use internal
induction even for formulas with unbounded quantifiers. -/

def Zero (V : Relation U) (x : U) := ∀ y, ¬Mem V y x

def Discrete (V : Relation U) (x : U) :=
  Zero V x ∨ ∃ y, Mem V y x ∧ Check.Succ V y x

def Natural (V : Relation U) (x : U) :=
  Head.Ord V x ∧ Discrete V x ∧ ∀ y, Mem V y x → Discrete V y

variable [Nonempty U]
omit [Nonempty U] in
theorem check_Zero (a : Term Γ f) : Def V Γ (fun z => Zero V (f z)) := by
  have u : Def V Γ (fun z => ∀ y, Mem V y (f z) → y≠y) := by kp_form
  exact u.congr fun _ => ⟨fun e y l => e _ l rfl,fun b y h => (b y h).elim⟩

theorem check_Discrete (a : Term Γ f) : Def V Γ (fun z => Discrete V (f z)) := by
  unfold Discrete;kp_form

theorem check_Natural (a : Term Γ f) : Def V Γ (fun z => Natural V (f z)) := by
  unfold Natural;kp_form

omit [Nonempty U] in
theorem Natural.zero (e : Zero V x) : Natural V x :=
  ⟨⟨fun _ m => (e _ m).elim,fun _ m => (e _ m).elim⟩,.inl e,fun _ m => (e _ m).elim⟩

omit [Nonempty U] in
theorem Natural.down (h : Natural V x) (l : Mem V y x) : Natural V y :=
  ⟨PairLex.member_ord h.1 l,h.2.2 _ l,fun _ k => h.2.2 _ (h.1.1 _ l _ k)⟩

omit [Nonempty U] in
theorem Natural.step (h : Natural V x) (u : Check.Succ V x y) : Natural V y := by
  refine ⟨Canonical.ord_succ h.1 u,.inr ⟨_,(u _).mpr (.inr rfl),u⟩,?_⟩
  intro z m
  rcases (u z).mp m with k|rfl
  · exact h.2.2 _ k
  exact h.2.1

namespace KP
variable (M : KP V)
include M

theorem inductive_set : ∃ a, Head.Inductive V a := by
  have e := M.basic _ .infinity (fun _ => Classical.arbitrary U)
    (fun _ _ => False) (fun _ => trivial)
  obtain ⟨a,v⟩ := e
  have b := (Head.inductive_real 0 (by decide) (by decide)).mp v
  rw [update_self] at b
  exact ⟨_,b⟩

theorem nat_in (h : Head.Inductive V a) : ∀ x, Natural V x → Mem V x a := by
  refine M.induction (FO.small (P:=fun x => Natural V x → Mem V x a) (by kp_form)) ?_
  intro x ih m
  rcases m.2.1 with l|⟨y,k,s⟩
  · obtain ⟨u,p,q⟩ := h.1
    have r : x=u := M.facts.ext _ _ fun z => iff_of_false (l _) (q _)
    exact r.symm ▸ p
  obtain ⟨u,p,q⟩ := h.2 y (ih _ k (m.down k))
  have e : x=u := M.facts.ext _ _ fun z => (s z).trans (q z).symm
  exact e.symm ▸ p

theorem omega_exists : ∃ w, Head.Omega V w := by
  obtain ⟨a,i⟩ := M.inductive_set
  obtain ⟨w,m⟩ := M.separate a (check_Natural ident)
  refine ⟨w,⟨?_,?_⟩,fun _ h _ e => M.nat_in h _ ((m _).mp e).2⟩
  · obtain ⟨x,t,v⟩ := i.1
    exact ⟨x,(m _).mpr ⟨t,Natural.zero v⟩,v⟩
  intro x u
  obtain ⟨p,z⟩ := (m _).mp u
  obtain ⟨y,k,q⟩ := i.2 x p
  exact ⟨y,(m _).mpr ⟨k,z.step q⟩,q⟩

theorem omega_iff (h : Head.Omega V w) (x : U) : Mem V x w ↔ Natural V x := by
  refine ⟨?_,M.nat_in h.1 x⟩
  obtain ⟨s,t⟩ := M.separate w (check_Natural ident)
  have v : Head.Inductive V s := by
    obtain ⟨y,e,n⟩ := h.1.1
    refine ⟨⟨y,(t _).mpr ⟨e,Natural.zero n⟩,n⟩,?_⟩
    intro i a
    obtain ⟨m,l⟩ := (t i).mp a
    obtain ⟨r,k,u⟩ := h.1.2 i m
    exact ⟨r,(t _).mpr ⟨k,l.step u⟩,u⟩
  exact fun e => ((t x).mp (h.2 s v x e)).2

theorem omega_ord (l : Head.Omega V w) : Head.Ord V w :=
  ⟨fun _ a _ b => (M.omega_iff l _).mpr (((M.omega_iff l _).mp a).down b),
    fun _ a => ((M.omega_iff l _).mp a).1.1⟩

theorem nat_induct (l : Head.Omega V w) {R : U → Prop} (d : FO V {id} R)
    (base : ∀ x, Zero V x → R x)
    (step : ∀ x, Mem V x w → R x → ∀ y, Check.Succ V x y → R y) :
    ∀ x, Mem V x w → R x := by
  refine M.induction ((FO.small (Def.mem ident (.const w))).imp d) ?_
  intro x ih m
  rcases ((M.omega_iff l _).mp m).2.1 with z|⟨y,k,s⟩
  · exact base x z
  have u := (M.omega_ord l).1 _ m _ k
  exact step y u (ih _ k u) x s

#print axioms omega_exists
#print axioms nat_induct
end KP

end
end GapStudy.Separation
