import KPLevels.ExternalPath

/-! On a set in L, absence of a minimum in a given subset
already produces a set sequence by bounded choice and ordinary
internal iteration. No separation of the class of bad points
is used. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

namespace KP
variable (M : KP V) [Nonempty U]
include M

theorem iterate_down (l : Constructible Truth.checks V) (n : Head.Omega V w)
    (x0 : Mem V x a) (q : ∀x, Mem V x a → ∃y, Mem V y a ∧ Graph.Entry V r y x) :
    ∃f, Fall V w a r f := by
  obtain ⟨b,g,t⟩ := M.uniform l (a:=a) (R:=fun x y => Mem V y a ∧ Graph.Entry V r y x)
    (by kp_form) q
  let P : Process V := {
    ok := fun y => Mem V y a
    start := fun y => y=x
    next := Graph.Entry V g
    initial := ⟨x,x0,rfl⟩
    first := fun _ _ _ p _ q => p.trans q.symm
    moves := fun _ m =>
      let ⟨y,_,e⟩ := t.1 _ m
      ⟨y,(t.2.2 _ _ e).2.2.1,e⟩
    unique := fun _ _ _ h _ p _ q => t.2.1 h p q
    root := E1.bounded (Def.eq ident (.const _))
    rule := E1.bounded (Def.entry (.const _) (ident.fst id) (.snd _ _))
    check := A1.bounded (Def.mem ident (.const _)) }
  have e := P.positive M (E1.bounded (Def.mem ident (.const a))) w
  obtain ⟨h,k⟩ := M.graph e (P.total M n) (P.single M n)
  obtain ⟨f,c,d⟩ := M.clean w a h
  have j (i y) : Graph.Entry V f i y ↔ Mem V i w ∧ P.Value w i y := by
    rw [d,k]
    exact ⟨fun p => p.2.2,fun p => ⟨p.1,p.2.ok p.1,p⟩⟩
  refine ⟨f,⟨c,?_⟩,fun _ _ v => ((d _ _).mp v).2.1,?_⟩
  · intro i m
    obtain ⟨z,q⟩ := P.total M n i m
    exact ⟨z,(j _ _).mpr ⟨m,q⟩,fun _ s => P.single M n m ((j _ _).mp s).2 q⟩
  intro i u y z p f0 f1
  obtain ⟨v,g0⟩ := (j _ _).mp f0
  exact (t.2.2 _ _ (g0.step M n v p ((j _ _).mp f1).2)).2.2.2

theorem least_or_fall (l : Constructible Truth.checks V) (n : Head.Omega V w) (d r : U) :
    HasLeast V d r ∨ ∃ f, Fall V w d r f := by
  by_cases m : HasLeast V d r
  · exact .inl m
  right
  unfold HasLeast at m
  push Not at m
  obtain ⟨b,⟨x,i,v⟩,t⟩ := m
  obtain ⟨a,k⟩ := M.separate d (Def.mem ident (.const b))
  have h : ∀x, Mem V x a → ∃y, Mem V y a ∧ Graph.Entry V r y x := by
    intro y m
    obtain ⟨j,p⟩ := (k _).mp m
    obtain ⟨z,w,u,v⟩ := t y j p
    exact ⟨z,(k _).mpr ⟨w,u⟩,v⟩
  obtain ⟨f,q⟩ := M.iterate_down l n ((k _).mpr ⟨i,v⟩) h
  exact ⟨f,q.1,fun _ _ e => ((k _).mp (q.2.1 _ _ e)).1,q.2.2⟩

#print axioms least_or_fall
end KP
end
end GapStudy.Separation
