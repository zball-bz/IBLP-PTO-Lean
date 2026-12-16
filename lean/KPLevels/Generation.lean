import KPLevels.Lists

/-! Every member of every stage in the fixed history, and every
one of its members, has a generated description. In particular a
set of witnesses is covered by the union of the successive finite
depths. No external induction on the length of the history occurs. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g i j k l m n o p q r s t u v w x y z η : U}

def AtIndex (V : Relation U) (g d i : U) :=
  ∀a v t, Levels.Row V g i a v t → ∀ x, Mem V x a → Mem V x d ∧ Sub V x d

theorem fo_at_index [Nonempty U] (g d : U) : FO V {id} (AtIndex V g d) := by
  unfold AtIndex
  apply foAll
  apply foAll
  apply foAll
  apply FO.imp
  · apply fo_row <;> kp_form
  apply FO.small;kp_form

namespace Generated
variable {R : Resource V c g} {D : Depth R} (h : Generated D d) [Nonempty U]
include h

theorem stages (r : Levels.History.Runs V η g z) : ∀ i, AtIndex V g d i := by
  refine R.H.kp.induction (fo_at_index _ _) ?_
  intro i ih a v t j x l
  obtain ⟨u,_,_,vac,lim,nxt⟩ := r.2.2.2.1 _ _ _ _ j
  by_cases q : Levels.Vacant V i
  · exact (vac q _ l).elim
  by_cases p : ∃k, Levels.Before V k i
  · obtain ⟨k,m⟩ := p
    obtain ⟨b,w,s,e⟩ := r.2.2.1 _ (.inl (u.down r.1 m.1))
    obtain ⟨f,z,u,g⟩ := (nxt k m _ _ _ e).1 x l
    have b0 : Sub V b d := fun y y0 => (ih k m.1 _ _ _ e y y0).1
    have xc := R.safe.1 _ (row_coords R.safe.1 R.graph j).2.1 _ l
    exact ⟨h.extract r e u g xc b0,fun y m => b0 _ ((g y).mp m).1⟩
  obtain ⟨k,m,b,w,s,e,v⟩ := (lim ⟨q,p⟩ x).mp l
  exact ih k m _ _ _ e x v

theorem contains (r : Levels.History.Runs V η g z) (l : Mem V a z) : Sub V a d := by
  obtain ⟨v,t,j⟩ := r.2.2.2.2
  exact (h.stages r _ _ _ _ j a l).2

end Generated

theorem Core.cover (H : Core V) [Nonempty U] (l : Constructible Truth.checks V) (a : U) :
    ∃ c g, ∃ R : Resource V c g, R.H=H ∧
    ∃ D : Depth R, ∀x, Mem V x a → Available V c D.all x := by
  obtain ⟨η,g,z,r,j⟩ := covers_level l a
  obtain ⟨c,s,w,_,v,_⟩ := H.ready η g z
  let R : Resource V c g := ⟨H,s,w,v,η,z,r⟩
  obtain ⟨D⟩ := R.depth
  obtain ⟨d,f⟩ := D.set
  have h : Generated D d := f
  exact ⟨c,g,R,rfl,D,fun x m => (f _).mp (h.contains r j x m)⟩

#print axioms Core.cover
end
end GapStudy.Separation
