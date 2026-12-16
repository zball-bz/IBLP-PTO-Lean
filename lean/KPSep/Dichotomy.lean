import KPSep.Bad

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

/-! A rank map uses every ordinal below its target and has
exactly the given domain. A descent is a single set graph on
the entire internal ω. -/
def RankMap (D : Chain V) (b g : U) :=
  Head.Ord V b ∧ (∀x, D.node x ↔ ∃i, Graph.Entry V g x i) ∧
  (∀i, Mem V i b ↔ ∃x, Graph.Entry V g x i) ∧
  ∀ x y i j, Graph.Entry V g x i → Graph.Entry V g y j →
    (x=y ↔ i=j) ∧ (D.lt x y ↔ Mem V i j)

def Descent (D : Chain V) (w g : U) :=
  (∀i, Mem V i w ↔ ∃x, Graph.Entry V g i x) ∧
  SingleOn V w (Graph.Entry V g) ∧
  (∀ i x, Graph.Entry V g i x → D.node x) ∧
  ∀ i j x y, Check.Succ V i j → Graph.Entry V g i x → Graph.Entry V g j y → D.lt y x

def RankedOrder (D : Chain V) := ∃ b g, D.RankMap b g
def Descending (D : Chain V) (w : U) := ∃g, D.Descent w g

variable [Nonempty U] (M : KP V)
include M

theorem all_good (k : D.Bounded a) (h : ∀ x, D.node x → D.Good x) : D.RankedOrder := by
  obtain ⟨s,u⟩ := D.nodes.apart M a
  have c (x) : Mem V x s ↔ D.node x := (u x).trans (and_iff_right_of_imp (k.typed _))
  have seg : D.Segment s :=
    ⟨fun _ q => (c _).mp q,fun _ _ _ l => (c _).mpr (D.domain l).1⟩
  have d : TotalOn V s D.Ranked := fun _ q => h _ ((c _).mp q)
  obtain ⟨b,_,o,w,_⟩ := assemble M seg d
  obtain ⟨g,f⟩ := M.graph (ranked D M) d (fun _ _ _ _ p q => p.unique M q)
  refine ⟨b,g,o,?_,?_,?_⟩
  · intro x
    constructor
    · intro q
      obtain ⟨i,r⟩ := h _ q
      exact ⟨i,(f _ _).mpr ⟨(c _).mpr q,r⟩⟩
    rintro ⟨i,m⟩
    exact (c _).mp ((f _ _).mp m).1
  · intro i
    exact (w _).trans (exists_congr fun _ => (f _ _).symm)
  intro x y i j t r
  have p := ((f _ _).mp t).2
  have q := ((f _ _).mp r).2
  exact ⟨⟨by rintro rfl;exact p.unique M q,by rintro rfl;exact p.point M q⟩,p.order M q⟩

theorem with_bad (k : D.Bounded a) (l : Head.Omega V w) (s : Delta2 V w)
    (q : Names V a w h) (e : ∃x, D.Bad x) : D.Descending w := by
  let P := descend M k e
  obtain ⟨g,d⟩ := M.replace_process l s q P (fun _ b => k.typed _ b.1)
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i
    constructor
    · intro t;obtain ⟨x,r⟩ := P.total M l i t
      exact ⟨x,(d _ _).mpr ⟨t,r⟩⟩
    rintro ⟨x,r⟩;exact ((d _ _).mp r).1
  · intro i p x y t u
    exact P.single M l p ((d _ _).mp t).2 ((d _ _).mp u).2
  · intro i x t
    obtain ⟨m,z⟩ := (d _ _).mp t
    exact (z.ok m).1
  intro i j x y f p t
  obtain ⟨m,z⟩ := (d _ _).mp p
  exact (z.step M l m f ((d _ _).mp t).2).1

theorem dichotomy (k : D.Bounded a) (l : Head.Omega V w) (s : Delta2 V w)
    (q : Names V a w h) : D.Descending w ∨ D.RankedOrder := by
  by_cases b : ∃x, D.Bad x
  · exact .inl (with_bad M k l s q b)
  exact .inr (all_good M k (fun x e => of_not_not fun f => b ⟨x,e,f⟩))

#print axioms dichotomy

end Chain
end
end GapStudy.Separation
