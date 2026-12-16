import KPLevels.Select

/-! Selection for total bounded relations. The ordinal-coded
calculation provides least choices on the collected set of
witnesses. The witnesses and the selection graph are both sets. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g i j k l m n o p q r s t u v w x y z η : U}

def Uniform (V : Relation U) (a b f : U) (R : U → U → Prop) :=
  (∀ x, Mem V x a → ∃y, Mem V y b ∧ Graph.Entry V f x y) ∧
  SingleOn V a (Graph.Entry V f) ∧
  ∀ x y, Graph.Entry V f x y → Mem V x a ∧ Mem V y b ∧ R x y

theorem KP.uniform (M : KP V) [Nonempty U] (l : Constructible Truth.checks V)
    {R : U → U → Prop} (d : Def V (up {id} id) (fun z : U × U => R z.1 z.2))
    (e : TotalOn V a R) : ∃ b f, Uniform V a b f R := by
  obtain ⟨b,t⟩ := M.collection d a e
  obtain ⟨u,w⟩ := M.listed l b
  let P := fun x y => R x y ∧ ∀z, Mem V z b → R x z → Graph.Entry V u y z
  have defn : Def V (up {id} id) (fun z : U × U => P z.1 z.2) :=
    d.and (dAll (.const _) ((Stages.reindex d ((ident.fst id).fst id) (.snd _ _)).imp
      (Def.entry (.const _) ((Term.snd _ id).fst id) (.snd _ _))))
  obtain ⟨f,h⟩ := M.relation a b (R:=P) (D1.bounded defn)
  refine ⟨b,f,?_,?_,fun x y k => ((h _ _).mp k).imp id (fun t => ⟨t.1,t.2.1⟩)⟩
  · intro x m
    obtain ⟨y,k,v⟩ := t x m
    have q : Def V {id} (fun y => R x y) := Stages.reindex d (.const _) ident
    obtain ⟨z,u0,j,p⟩ := w.1.minimal M q ⟨y,⟨k,w.2 _ k⟩,v⟩
    exact ⟨z,u0.1,(h _ _).mpr ⟨m,u0.1,j,fun _ n => p _ ⟨n,w.2 _ n⟩⟩⟩
  intro x _ y z p q
  obtain ⟨_,m,r,k⟩ := (h _ _).mp p
  obtain ⟨_,n,t,f⟩ := (h _ _).mp q
  exact w.1.1 _ m _ n (k _ n t) (f _ m r)

#print axioms KP.uniform
end
end GapStudy.Separation
