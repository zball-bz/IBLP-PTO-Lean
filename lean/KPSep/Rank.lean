import KPSep.Linear

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f h k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! The same ordinal comparison is used to enumerate a class of
stages and to analyse an arbitrary set order. An isomorphism
witness is used only on its indicated rectangle. -/
namespace Chain
variable {i j g : U}
def Chart (D : Chain V) (P : U → Prop) (b a g : U) :=
  (∀ x, Mem V x b → P x → ∃ y, Mem V y a ∧ Graph.Entry V g x y) ∧
  (∀ y, Mem V y a → ∃ x, Mem V x b ∧ P x ∧ Graph.Entry V g x y) ∧
  (∀ x, Mem V x b → P x → ∀ i, Mem V i a → Graph.Entry V g x i →
    ∀ y, Mem V y b → P y → ∀ j, Mem V j a → Graph.Entry V g y j →
      (x=y ↔ i=j) ∧ (D.lt x y ↔ Mem V i j))

def Pred (D : Chain V) (x y : U) := D.lt y x

def Match (D : Chain V) (x a g : U) := D.Chart (D.Pred x) (D.box x) a g

def Ranked (D : Chain V) (x a : U) :=
  D.node x ∧ Head.Ord V a ∧ ∃ g, D.Match x a g

def Good (D : Chain V) (x : U) := ∃ a, D.Ranked x a

variable (D : Chain V)
theorem Match.left (v : D.Match x a g) (h : D.lt y x) :
    ∃ j, Mem V j a ∧ Graph.Entry V g y j := v.1 y (D.bound h) h
theorem Match.right (v : D.Match x a g) (h : Mem V i a) :
    ∃ y, D.lt y x ∧ Graph.Entry V g y i :=
  let ⟨_,_,l,k⟩ := v.2.1 _ h
  ⟨_,l,k⟩

variable {D}
theorem Match.compare (v : D.Match x a g) (u : D.lt y x) (t : Mem V i a)
    (f : Graph.Entry V g y i) (r : D.lt z x) (w : Mem V j a) (q : Graph.Entry V g z j) :
    (y=z ↔ i=j) ∧ (D.lt y z ↔ Mem V i j) :=
  v.2.2 y (D.bound u) u i t f z (D.bound r) r j w q

end Chain

variable (D : Chain V) [Nonempty U] {g : X → U}
theorem d1_Match (M : KP V) (x : Term Γ f) (y : Term Γ g) (z : Term Γ h) :
    D1 V Γ (fun q => D.Match (f q) (g q) (h q)) := by
  unfold Chain.Match Chain.Chart Chain.Pred
  d1_form

theorem ranked (M : KP V) : Binary V D.Ranked := by
  unfold Binary Chain.Ranked
  refine E1.and M (chain_node D (ident.fst _)).1
    (E1.and M (E1.bounded (check_Ord (.snd _ _))) (E1.exists' M ?_))
  exact (d1_Match D M ((ident.fst id).fst id) ((Term.snd _ id).fst id) (.snd _ _)).1

theorem good (M : KP V) (c : Term Γ f) : E1 V Γ (fun x => D.Good (f x)) :=
  E1.exists' M ((ranked D M).read (c.fst id) (.snd _ _))

#print axioms d1_Match
#print axioms ranked

end
end GapStudy.Separation
