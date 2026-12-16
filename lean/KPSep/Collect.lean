import KPSep.Unique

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

def Segment (D : Chain V) (c : U) :=
  (∀ x, Mem V x c → D.node x) ∧ ∀ x, Mem V x c → ∀ y, D.lt y x → Mem V y c

/-- Compatibility of the collected initial segment rankings follows
from uniqueness, without selecting a sequence of witnesses. -/
theorem assemble (M : KP V) [Nonempty U] (seg : D.Segment c)
    (h : ∀ x, Mem V x c → D.Good x) :
    ∃ a g, Head.Ord V a ∧ ImageOf V c D.Ranked a ∧
      ∀ P b, (∀ x, Mem V x c ↔ Mem V x b ∧ P x) → D.Chart P b a g := by
  have total : TotalOn V c D.Ranked := h
  have only : SingleOn V c D.Ranked := fun _ _ _ _ p q => p.unique M q
  obtain ⟨a,w⟩ := M.image (ranked D M) total only
  obtain ⟨g,f⟩ := M.graph (ranked D M) total only
  refine ⟨a,g,⟨?_,?_⟩,w,?_⟩
  · intro i l j t
    obtain ⟨x,u,d⟩ := (w i).mp l
    obtain ⟨y,z,k⟩ := d.right t
    exact (w _).mpr ⟨y,seg.2 _ u _ z,k⟩
  · intro i l
    obtain ⟨_,_,r⟩ := (w i).mp l
    exact r.2.1.1
  intro P b e
  refine ⟨?_,?_,?_⟩
  · intro x u t
    have z := (e _).mpr ⟨u,t⟩
    obtain ⟨i,y⟩ := h x z
    exact ⟨i,(w _).mpr ⟨_,z,y⟩,(f _ _).mpr ⟨z,y⟩⟩
  · intro y l
    obtain ⟨x,t,r⟩ := (w y).mp l
    obtain ⟨u,p⟩ := (e _).mp t
    exact ⟨x,u,p,(f _ _).mpr ⟨t,r⟩⟩
  intro x _ _ i _ z y _ _ j _ u
  have p := ((f _ _).mp z).2
  have q := ((f _ _).mp u).2
  exact ⟨⟨by rintro rfl;exact p.unique M q,by rintro rfl;exact p.point M q⟩,p.order M q⟩

theorem interval (M : KP V) (D : Chain V) (x : U) :
    ∃ b, ∀ y, Mem V y b ↔ D.lt y x := by
  obtain ⟨b,v⟩ := (chain_lt D ident (.const x)).apart M (D.box x)
  exact ⟨b,fun y => (v _).trans (and_iff_right_of_imp fun l => D.bound l)⟩

theorem close (M : KP V) [Nonempty U] (t : D.node x)
    (h : ∀ y, D.lt y x → D.Good y) : D.Good x := by
  obtain ⟨c,u⟩ := D.interval M x
  have a : D.Segment c :=
    ⟨fun _ l => (D.domain ((u _).mp l)).1,
      fun _ l _ p => (u _).mpr (D.trans p ((u _).mp l))⟩
  obtain ⟨b,g,o,_,p⟩ := assemble M a (fun _ l => h _ ((u _).mp l))
  exact ⟨b,t,o,g,p (D.Pred x) (D.box x) (fun _ =>
    (u _).trans (and_iff_right_of_imp (fun e => D.bound e)).symm)⟩

theorem one_worse (M : KP V) [Nonempty U] (t : D.node x) (h : ¬D.Good x) :
    ∃ y, D.lt y x ∧ ¬D.Good y := by
  by_contra! no
  exact h (close M t no)

#print axioms assemble
#print axioms one_worse

end Chain
end
end GapStudy.Separation
