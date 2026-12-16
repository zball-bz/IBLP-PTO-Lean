import KPLevels.Comprehension

/-! Read the actual family-coded ordering as a graph of pairs of
sets. Existence of least points is tested using intersections
with the given domain, which are themselves available families. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open GapStudy.ThreeSort
namespace Scene
variable (B : Scene V) [Nonempty U]

def Displays (E : B.model.F) (r : U) :=
  ∀x y : B.model.R, Graph.Entry V r x.val y.val ↔ B.ground.edge E x y

theorem display (E : B.model.F) : ∃r, B.Displays E r := by
  let P := fun x y => ∃z, Mem V z B.D ∧ B.realPair x y z ∧ Mem V z E.val
  obtain ⟨r,p⟩ := B.kp.relation B.D B.D (R:=P) (D1.bounded (by unfold P;kp_form))
  refine ⟨r,fun x y => (p _ _).trans ?_⟩
  constructor
  · rintro ⟨_,_,z,k,t,n⟩
    have e := (B.realPair_iff x y ⟨z,k⟩).mp t
    unfold Local.Ground.edge
    rw [e]
    exact n
  intro m
  let z := B.ground.pair x y
  exact ⟨x.property,y.property,z.val,z.property,(B.realPair_iff x y z).mpr rfl,m⟩

theorem ranked_clock (I E : B.model.F) (u : RealClock.Clock B.ground I E) :
    ∃r t f, B.Displays E r ∧ Linear V I.val r ∧ Rank V I.val r t f := by
  obtain ⟨r,p⟩ := B.display E
  have e : Linear V I.val r := by
    constructor
    · intro x m g
      let X : B.model.R := ⟨x,I.property _ m⟩
      exact u.1 X m ((p X X).mp g)
    · intro x y z m n l g h
      let X : B.model.R := ⟨x,I.property _ m⟩
      let Y : B.model.R := ⟨y,I.property _ n⟩
      let Z : B.model.R := ⟨z,I.property _ l⟩
      exact (p X Z).mpr (u.2.1 X Y Z m n l ((p X Y).mp g) ((p Y Z).mp h))
    intro x y m n
    let X : B.model.R := ⟨x,I.property _ m⟩
    let Y : B.model.R := ⟨y,I.property _ n⟩
    exact (u.2.2.1 X Y m n).imp (p X Y).mpr
      (fun t => t.imp (congrArg Subtype.val) (p Y X).mpr)
  have k : HasLeast V I.val r := by
    rintro b ⟨x,m,n⟩
    obtain ⟨a,q⟩ := B.kp.separate I.val (Def.mem ident (.const b))
    let Z : B.model.F := ⟨a,fun _ t => I.property _ ((q _).mp t).1⟩
    obtain ⟨i,j,t,v⟩ := u.2.2.2 Z ⟨⟨x,I.property _ m⟩,m,(q _).mpr ⟨m,n⟩⟩
    refine ⟨i.val,j,((q _).mp t).2,?_⟩
    intro y l s b
    let Y : B.model.R := ⟨y,I.property _ l⟩
    exact v Y l ((p Y i).mp b) ((q _).mpr ⟨l,s⟩)
  obtain ⟨t,f,q⟩ := (B.ranked.iff_least B.kp B.H.least I.property e).mpr k
  exact ⟨r,t,f,p,e,q⟩

def BeforeData (d r i g z : U) :=
  ∃j, Mem V j d ∧ Graph.Entry V r j i ∧ ∃x, Mem V x B.D ∧
    B.realPair j x z ∧ Graph.Entry V g j x

theorem before_data (d r : U) (v : Term Γ f0) (w : Term Γ f1) :
    Responds V Γ (fun y => B.BeforeData d r (f0 y) (f1 y)) := by
  intro Y Δ π m z t
  have i0 := m.term v
  have g0 := m.term w
  dsimp only [BeforeData]
  apply dSome (.const d)
  kp_form

theorem before_same (d r : U) (e : ∀j, Mem V j d → Graph.Entry V r j i →
    ∀x, Mem V x B.D → (Graph.Entry V g j x ↔ Graph.Entry V h j x)) :
    B.BeforeData d r i g=B.BeforeData d r i h := by
  funext z
  refine propext (exists_congr fun j => and_congr_right fun l => and_congr_right fun n => ?_)
  exact exists_congr fun x => and_congr_right fun k => and_congr Iff.rfl (e _ l n _ k)

#print axioms ranked_clock
end Scene
end
end GapStudy.Separation
