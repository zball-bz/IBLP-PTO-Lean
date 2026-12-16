import KPSep.Replacement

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

/-! The canonical bad predecessor is minimized in the ambient
ordinal order. No minimization in the tested line is used. -/

def Bad (D : Chain V) (x : U) := D.node x ∧ ¬D.Good x

def Least (D : Chain V) (x : U) := ∀ t, Mem V t x → D.node t → D.Good t

def Down (D : Chain V) (x y : U) := D.lt y x ∧ ∀ t, Mem V t y → D.lt t x → D.Good t

variable [Nonempty U] (M : KP V)
include M

theorem bad_test (D : Chain V) : A1 V {id} D.Bad :=
  A1.and M D.nodes.2 (A1.neg (good D M ident))

theorem least_test (D : Chain V) : E1 V {id} D.Least := by
  refine E1.below_all M ident ?_
  exact ((chain_node D (Term.snd _ id)).2.or M (good D M (Term.snd _ id))).congr
    fun _ => by tauto

theorem down_test (D : Chain V) : Binary V D.Down := by
  refine E1.and M (chain_lt D (.snd _ _) (ident.fst id)).1
    (E1.below_all M (.snd _ _) ?_)
  exact ((chain_lt D (Term.snd _ id) ((ident.fst id).fst id)).2.or M
    (good D M (Term.snd _ id))).congr fun _ => by tauto

theorem low_bad (h : ∃x, D.Bad x) : ∃ x, D.Bad x ∧ D.Least x := by
  obtain ⟨x,u,t⟩ := M.minimal (bad_test M D).first h
  exact ⟨x,u,fun y v k => of_not_not fun e => t _ v ⟨k,e⟩⟩

theorem next_bad (h : D.Bad x) : ∃ y, D.Bad y ∧ D.Down x y := by
  have d : FO V {id} (fun y => D.lt y x ∧ ¬D.Good y) :=
    (chain_lt D ident (.const _)).1.first.both (good D M ident).first.neg
  obtain ⟨y,⟨t,k⟩,u⟩ := M.minimal d (one_worse M h.1 h.2)
  exact ⟨y,⟨(D.domain t).1,k⟩,t,fun z l p => of_not_not fun q => u _ l ⟨p,q⟩⟩

structure Bounded (D : Chain V) (a : U) : Prop where
  ord : Head.Ord V a
  typed : ∀ x, D.node x → Mem V x a

def descend (u : D.Bounded a) (h : ∃x, D.Bad x) : Process V where
  ok := D.Bad
  start := D.Least
  next := D.Down
  initial := low_bad M h
  first := by
    intro x y t m z n
    rcases M.compare (PairLex.member_ord u.ord (u.typed _ t.1))
      (PairLex.member_ord u.ord (u.typed _ z.1)) with e|e|e
    · exact (t.2 (n _ e t.1)).elim
    · exact e
    exact (z.2 (m _ e z.1)).elim
  moves := fun _ t => next_bad M t
  unique := by
    intro x y z _ t m p n
    rcases M.compare (PairLex.member_ord u.ord (u.typed _ t.1))
      (PairLex.member_ord u.ord (u.typed _ p.1)) with e|e|e
    · exact (t.2 (n.2 _ e m.1)).elim
    · exact e
    exact (p.2 (m.2 _ e n.1)).elim
  root := least_test M D
  rule := down_test M D
  check := bad_test M D

#print axioms descend

end Chain
end
end GapStudy.Separation
