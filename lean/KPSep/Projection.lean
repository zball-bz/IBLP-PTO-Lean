import KPSep.Appearance

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


namespace Test

variable {T : Test V}

theorem ord (u : T.Mark a t) : Head.Ord V t :=
  let ⟨_,_,e⟩ := u
  e.2.1

def stages [Nonempty U] (T : Test V) (M : KP V) (a : U) : Chain V where
  node := T.Mark a
  lt x y := T.Mark a x ∧ T.Mark a y ∧ Mem V x y
  box := id
  nodes := d1_Mark M T (.const a) ident
  defined := by d1_form
  term := ident
  domain := fun _ _ e => ⟨e.1,e.2.1⟩
  bound := fun _ _ e => e.2.2
  trans := fun _ _ _ l r => ⟨l.1,r.2.1,(ord r.2.1).1 _ r.2.2 _ l.2.2⟩
  irrefl := fun x k => M.no_self x k.2.2
  line := by
    intro x y u v
    exact (M.compare (ord u) (ord v)).imp (fun p => ⟨u,v,p⟩)
      (fun h => h.imp_right fun p => ⟨v,u,p⟩)

variable [Nonempty U] (M : KP V)
include M

theorem all_stages (T : Test V) (a : U) : (T.stages M a).OrdinalClass :=
  ⟨fun _ h => ord h,fun _ _ h => h.2.2,fun _ _ u v l => ⟨u,v,l⟩⟩

theorem bound (T : Test V) (o : Head.Ord V a) (u : Head.Ord V b) (h : Larger V b a) :
    ∃ s, ∀ t, T.Mark a t → Mem V t s := by
  have w : Binary V (T.Label a) := (d1_Label M T (.const a) (ident.fst _) (.snd _ _)).1
  exact Chain.bound_labels M (all_stages M T a) u h w
    (fun _ _ _ t => t.1.1) (fun _ m => T.found M m)
    (fun _ _ _ _ => T.unique M o) (fun _ _ _ _ _ r t => T.distinct M r.1 t.1)

theorem separated (T : Test V) (o : Head.Ord V a) (u : Head.Ord V b) (h : Larger V b a) :
    Separated V a T.Event := by
  obtain ⟨s,v⟩ := bound M T o u h
  have w : D1 V {id} (fun x => ∃ t, Mem V t s ∧ T.Fresh a t x) := by d1_form
  obtain ⟨z,q⟩ := w.apart M a
  refine ⟨z,fun x => (q x).trans (and_congr_right fun k => ?_)⟩
  constructor
  · rintro ⟨t,_,p⟩
    exact ⟨t,p.2.1,p.2.2.1⟩
  intro e
  obtain ⟨t,l⟩ := T.least M e k
  exact ⟨t,v _ ⟨x,k,l⟩,l⟩

#print axioms separated
end Test

end
end GapStudy.Separation
