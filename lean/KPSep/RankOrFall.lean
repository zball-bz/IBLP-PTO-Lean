import KPSep.Countable

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f f0 f1 f2 f3 f4 : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

variable {g i j k : U}

/-! The order, its domain and the descending sequence are actual
objects of the model. A model is allowed to have nonstandard ω. -/

structure Linear (V : Relation U) (d r : U) : Prop where
  irrefl : ∀ x, Mem V x d → ¬Graph.Entry V r x x
  trans : ∀ x y z, Mem V x d → Mem V y d → Mem V z d → Graph.Entry V r x y →
    Graph.Entry V r y z → Graph.Entry V r x z
  total : ∀ x y, Mem V x d → Mem V y d → Graph.Entry V r x y ∨ x=y ∨ Graph.Entry V r y x

def Rank (V : Relation U) (d r b g : U) :=
  Head.Ord V b ∧ Graph.Surj V g d b ∧
  ∀ x y i j, Graph.Entry V g x i → Graph.Entry V g y j →
    (x=y ↔ i=j) ∧ (Graph.Entry V r x y ↔ Mem V i j)

def Fall (V : Relation U) (w d r f : U) :=
  Graph.OnDomain V f w ∧ (∀ i x, Graph.Entry V f i x → Mem V x d) ∧
  ∀ i j x y, Check.Succ V i j → Graph.Entry V f i x → Graph.Entry V f j y →
    Graph.Entry V r y x

def Ranking (V : Relation U) (a w : U) := ∀ d r, Sub V d a → Linear V d r →
  (∃ g, Fall V w d r g) ∨ ∃ b g, Rank V d r b g

namespace Linear
variable [Nonempty U]
def order (e : Linear V d r) : Chain V where
  node x := Mem V x d
  lt x y := Mem V x d ∧ Mem V y d ∧ Graph.Entry V r x y
  box _ := d
  nodes := D1.bounded (by kp_form)
  defined := D1.bounded (by kp_form)
  term := .const _
  domain := fun _ _ h => ⟨h.1,h.2.1⟩
  bound := fun _ _ h => h.1
  trans := fun _ _ _ h q => ⟨h.1,q.2.1,e.trans _ _ _ h.1 h.2.1 q.2.1 h.2.2 q.2.2⟩
  irrefl := fun x h => e.irrefl x h.1 h.2.2
  line := fun x y h q => (e.total _ _ h q).imp (fun t => ⟨h,q,t⟩)
    (fun t => t.imp_right fun t => ⟨q,h,t⟩)

variable (M : KP V) {e : Linear V d r}
include M

theorem ranked (u : e.order.RankMap b g) : ∃ f, Rank V d r b f := by
  obtain ⟨f,h,q⟩ := M.clean d b g
  have m (x i) : Graph.Entry V f x i ↔ Graph.Entry V g x i :=
    (q _ _).trans ⟨fun k => k.2.2, fun k =>
      ⟨(u.2.1 _).mpr ⟨_,k⟩,(u.2.2.1 _).mpr ⟨_,k⟩,k⟩⟩
  refine ⟨f,u.1,⟨⟨h,?_⟩,?_⟩,?_⟩
  · intro x v
    obtain ⟨i,w⟩ := (u.2.1 x).mp v
    exact ⟨i,(m _ _).mpr w,fun j t => (u.2.2.2 _ _ _ _ ((m _ _).mp t) w).1.mp rfl⟩
  · intro i;exact (u.2.2.1 i).trans (exists_congr fun _ => (m _ _).symm)
  intro x y i j a p
  have v := u.2.2.2 _ _ _ _ ((m _ _).mp a) ((m _ _).mp p)
  exact ⟨v.1,(show Graph.Entry V r x y ↔ e.order.lt x y from
    ⟨fun l => ⟨((q _ _).mp a).1,((q _ _).mp p).1,l⟩,fun l => l.2.2⟩).trans v.2⟩

theorem descent (u : e.order.Descent w g) : ∃ f, Fall V w d r f := by
  obtain ⟨f,h,q⟩ := M.clean w d g
  refine ⟨f,⟨h,?_⟩,fun _ _ a => ((q _ _).mp a).2.1,?_⟩
  · intro i m
    obtain ⟨x,u0⟩ := (u.1 _).mp m
    exact ⟨x,(q _ _).mpr ⟨m,u.2.2.1 _ _ u0,u0⟩,fun _ s => u.2.1 m ((q _ _).mp s).2.2 u0⟩
  intro i j x y b a t
  exact (u.2.2.2 _ _ _ _ b ((q _ _).mp a).2.2 ((q _ _).mp t).2.2).2.2

end Linear

theorem KP.rank_or_fall [Nonempty U] (M : KP V) (l : Head.Omega V w) (o : Head.Ord V a)
    (s : Delta2 V w) (q : Names V a w g) : Ranking V a w := by
  intro d r sub e
  rcases Chain.dichotomy M (D:=e.order) ⟨o,sub⟩ l s q with ⟨_,h⟩|⟨b,_,h⟩
  · exact .inl (Linear.descent M h)
  exact .inr ⟨b,Linear.ranked M h⟩

#print axioms KP.rank_or_fall

end
end GapStudy.Separation
