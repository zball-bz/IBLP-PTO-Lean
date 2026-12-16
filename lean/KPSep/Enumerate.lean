import KPSep.Collect

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

namespace Chain
variable {i j k g h : U} {D : Chain V}

/-! An ordinal-indexed proper class of marked stages has a
set-sized initial segment of any prescribed ordinal type. -/
def OrdinalClass (D : Chain V) :=
  (∀ x, D.node x → Head.Ord V x) ∧ (∀ x y, D.lt x y → Mem V x y) ∧
    ∀ x y, D.node x → D.node y → Mem V x y → D.lt x y

def Uncovered (D : Chain V) := ∀ b, ∃ x, D.node x ∧ ¬Mem V x b

variable [Nonempty U] (M : KP V)
include M

theorem complete (o : D.OrdinalClass) (l : D.Uncovered) (b : Head.Ord V a)
    (e : ∀ y, Mem V y a → ∃ x, D.Ranked x y) : ∃ x, D.Ranked x a := by
  have d : Binary V (fun y x => D.Ranked x y) :=
    (ranked D M).read (Term.snd _ id) (ident.fst id)
  obtain ⟨s,f⟩ := M.image d (a:=a) e (fun _ _ _ _ p q => p.point M q)
  obtain ⟨c,⟨u,t⟩,m⟩ := M.minimal (D.nodes.1.and M
    (E1.bounded (Def.mem ident (Term.const s)).neg)).first (l s)
  have prev (x) : Mem V x s ↔ D.lt x c := by
    constructor
    · intro z
      obtain ⟨i,q,r⟩ := (f _).mp z
      rcases D.line r.1 u with p|rfl|h
      · exact p
      · exact (t z).elim
      obtain ⟨j,n,p⟩ := r.left h
      exact (t ((f _).mpr ⟨j,b.1 _ q _ n,p⟩)).elim
    intro r
    exact of_not_not (fun a => m x (o.2.1 x c r) ⟨(D.domain r).1,a⟩)
  have z : D.Segment s :=
    ⟨fun _ h => (D.domain ((prev _).mp h)).1,
     fun _ h _ k => (prev _).mpr (D.trans k ((prev _).mp h))⟩
  obtain ⟨x,g,y,v,p⟩ := assemble M z (fun _ h =>
    let ⟨j,_,w⟩ := (f _).mp h
    ⟨j,w⟩)
  have w : x=a := by
    apply M.facts.ext
    intro j
    rw [v]
    constructor
    · rintro ⟨u,n,r⟩
      obtain ⟨i,l,i0⟩ := (f _).mp n
      exact i0.unique M r ▸ l
    intro l
    obtain ⟨t,q⟩ := e j l
    exact ⟨t,(f t).mpr ⟨j,l,q⟩,q⟩
  subst x
  exact ⟨c,u,b,g,p (D.Pred c) (D.box c)
    (fun _ => (prev _).trans (and_iff_right_of_imp fun q => D.bound q).symm)⟩

theorem all_types (o : D.OrdinalClass) (l : D.Uncovered) :
    ∀ a, Head.Ord V a → ∃ x, D.Ranked x a := by
  have t : FO V {id} (fun a => Head.Ord V a → ∃ x, D.Ranked x a) :=
    (FO.small (check_Ord ident)).imp
      (E1.exists' (P:=fun a x => D.Ranked x a) M
        ((ranked D M).read (.snd _ _) (ident.fst id))).first
  refine M.induction t ?_
  intro a ih b
  exact complete M o l b fun y k => ih y k (PairLex.member_ord b k)

#print axioms all_types

end Chain
end
end GapStudy.Separation
