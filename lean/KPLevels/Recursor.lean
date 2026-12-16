import KPLevels.RankedL

/-! Bounded recursions over a ranked set order. The record
address is an ordered pair of a stage and a query. The read
rule may use the entire strict past of the current stage. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d f g h i j k l m n o p q r s t u v w x y z η : U}

structure Recursor (V : Relation U) (d r a : U) where
  op : U → U → U → Prop
  test : ∀ {X : Type} {Γ : Set (X → U)} {f0 f1 f2 : X → U},
    Term Γ f0 → Term Γ f1 → Term Γ f2 →
    Def V Γ (fun z => op (f0 z) (f1 z) (f2 z))
  past : ∀ ⦃i x g h⦄, Mem V i d → Mem V x a →
    (∀j, Mem V j d → Graph.Entry V r j i → ∀y, Mem V y a →
      (Graph.Entry V g j y ↔ Graph.Entry V h j y)) →
    (op i x g ↔ op i x h)

theorem check_op (R : Recursor V d r a) (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => R.op (f0 z) (f1 z) (f2 z)) := R.test u v w

theorem Rank.induction (h : Rank V d r b f) (M : KP V) [Nonempty U] {P : U → Prop}
    (t : FO V {id} P)
    (e : ∀i, Mem V i d → (∀j, Mem V j d → Graph.Entry V r j i → P j) → P i) :
    ∀i, Mem V i d → P i := by
  have u : FO V {id} (fun y => ∀i, Mem V i d → Graph.Entry V f i y → P i) := by
    apply foAll
    apply FO.imp
    · apply FO.small;kp_form
    apply FO.imp
    · apply FO.small;kp_form
    exact t.comp (one_map (.snd _ _))
  have q := M.induction u (fun z ih i m p => e _ m fun j n k => by
    obtain ⟨v,l,_⟩ := h.2.1.1.2 _ n
    exact ih v ((h.2.2 _ _ _ _ l p).2.mp k) j n l)
  intro i m
  obtain ⟨z,p,_⟩ := h.2.1.1.2 _ m
  exact q _ i m p

def AtMost (V : Relation U) (r x i : U) := Graph.Entry V r x i ∨ x=i

theorem check_AtMost (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => AtMost V (f0 z) (f1 z) (f2 z)) := by unfold AtMost;kp_form

theorem AtMost.down (p : AtMost V r j i) (e : Linear V d r)
    (i0 : Mem V i d) (j0 : Mem V j d) (k0 : Mem V k d) (q : Graph.Entry V r k j) :
    Graph.Entry V r k i :=
  p.elim (e.trans k j i k0 j0 i0 q) (fun v => v ▸ q)

def Correct (R : Recursor V d r a) (i g : U) :=
  ∀j, Mem V j d → AtMost V r j i → ∀x, Mem V x a → (Graph.Entry V g j x ↔ R.op j x g)

def RecursOn (R : Recursor V d r a) (s g : U) :=
  ∀i, Mem V i s → ∀x, Mem V x a → (Graph.Entry V g i x ↔ R.op i x g)

theorem check_Correct [Nonempty U] (R : Recursor V d r a) (u : Term Γ f0) (v : Term Γ f1) :
    Def V Γ (fun z => Correct R (f0 z) (f1 z)) := by unfold Correct;kp_form

namespace Correct
variable {R : Recursor V d r a} (M : KP V) [Nonempty U]
    (e : Linear V d r) (k0 : Rank V d r b f)

omit [Nonempty U] in
theorem cut (h : Correct R i g) (e : Linear V d r) (m : Mem V i d)
    (t : Mem V j d) (p : AtMost V r j i) : Correct R j g := by
  intro k u v
  rcases v with v|rfl
  · exact h k u (.inl (p.down e m t u v))
  exact h _ u p

include M e k0
theorem same (p : Correct R i g) (q : Correct R i h) (m : Mem V i d) :
    ∀x, Mem V x a → (Graph.Entry V g i x ↔ Graph.Entry V h i x) := by
  have d0 : Def V {id} (fun j => AtMost V r j i → ∀x, Mem V x a →
      (Graph.Entry V g j x ↔ Graph.Entry V h j x)) := by kp_form
  refine k0.induction M (.small d0) ?_ i m (.inr rfl)
  intro j t ih u x v
  exact (p _ t u _ v).trans ((R.past t v (fun k l y => ih _ l y (.inl (u.down e m t l y)))).trans
    (q _ t u _ v).symm)

#print axioms same
end Correct
end
end GapStudy.Separation
