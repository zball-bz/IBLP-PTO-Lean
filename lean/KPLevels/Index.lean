import KPLevels.Coherent

/-! The actual ordinal height of a history is bounded below by
every ordinal occurring in its terminal level. The induction
predicate uses the graph and its rows only, not a truth predicate. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}

theorem foAll {R : X → U → Prop} (d : FO V (up Γ id) (fun z => R z.1 z.2)) :
    FO V Γ (fun x => ∀ y, R x y) := d.all

theorem foSome {R : X → U → Prop} (d : FO V (up Γ id) (fun z => R z.1 z.2)) :
    FO V Γ (fun x => ∃ y, R x y) := d.some

theorem fo_row [Nonempty U] (p : Term Γ f) (q : Term Γ g)
    (r0 : Term Γ h) (s0 : Term Γ i) (t0 : Term Γ j) :
    FO V Γ (fun z => Levels.Row V (f z) (g z) (h z) (i z) (j z)) := by
  unfold Levels.Row Levels.Triple
  apply foSome
  apply FO.both
  · apply FO.small;kp_form
  apply foSome
  apply foSome
  apply FO.small;kp_form

def RightHeight (V : Relation U) (g i : U) :=
  ∀ a v t, Levels.Row V g i a v t → ∀ x, Mem V x a → Head.Ord V x → Mem V x i

theorem fo_height [Nonempty U] (g : U) : FO V {id} (RightHeight V g) := by
  unfold RightHeight
  apply foAll
  apply foAll
  apply foAll
  apply FO.imp
  · apply fo_row <;> kp_form
  apply FO.small
  kp_form

namespace KP
variable (M : KP V) [Nonempty U] {η g i v : U}
include M

theorem height {L : Levels.Local U} (d : Levels.History V L η g z) (i : U) :
    RightHeight V g i := by
  refine M.induction (fo_height g) ?_ i
  intro i ih a v t h x m o
  obtain ⟨r,_,_,vac,lim,step⟩ := d.2.2.2.1 _ _ _ _ h
  have u := r.ord d.1
  by_cases q : Levels.Vacant V i
  · exact (vac q x m).elim
  by_cases k : ∃ j, Levels.Before V j i
  · obtain ⟨j,n⟩ := k
    obtain ⟨b,w,s,l⟩ := d.2.2.1 _ (.inl (r.down d.1 n.1))
    obtain ⟨f,p,_,e⟩ := (step j n _ _ _ l).1 _ m
    have sub : Sub V x j := fun y w => ih j n.1 _ _ _ l y ((e y).mp w).1
      (PairLex.member_ord o w)
    by_cases same : x=j
    · exact same.symm ▸ n.1
    exact u.1 _ n.1 _ (M.below o (PairLex.member_ord u n.1) sub same)
  obtain ⟨j,n,b,w,s,l,e⟩ := (lim ⟨q,k⟩ x).mp m
  exact u.1 _ n _ (ih j n _ _ _ l x e o)

theorem level_bound {L : Levels.Local U} (d : Levels.History V L η g z)
    (m : Mem V x z) (o : Head.Ord V x) : Mem V x η := by
  obtain ⟨v,t,l⟩ := d.2.2.2.2
  exact M.height d _ _ _ _ l x m o
end KP

#print axioms KP.level_bound
end
end GapStudy.Separation
