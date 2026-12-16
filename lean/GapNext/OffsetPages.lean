import GapNext.OffsetInterpret

/-! Internal finite name tables are ordinary elements of the open cut. A fresh entry can be appended with pairing and union. Ambiguous graphs read a fixed default and are never used as implicit choice functions. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Port
variable (C : Port V)


variable (f : C.Obj) (i : Num V) (y : C.Obj)
def Row := Graph.Entry C.rel f (C.digits i) y
def One := C.Row f i y ∧ ∀ v, C.Row f i v → v=y

noncomputable section
open Classical

def lookup (f : C.Obj) (i : Num V) :=
  if h : ∃ y, C.One f i y then h.choose else C.om

theorem found (h : C.One f i y) : C.lookup f i=y := by
  have m : ∃ t, C.One f i t := ⟨y,h⟩
  rw [lookup,dif_pos m]
  exact h.2 _ m.choose_spec.1

theorem spec : C.lookup f i=y ↔ C.One f i y ∨
    (¬∃ t, C.One f i t) ∧ y=C.om := by
  by_cases p : ∃ t, C.One f i t
  · obtain ⟨w,k⟩ := p
    rw [C.found _ _ _ k]
    exact ⟨fun g => .inl (g ▸ k),fun h => (h.resolve_right
      (fun q => q.1 ⟨_,k⟩)).2 w k.1⟩
  rw [lookup,dif_neg p]
  exact ⟨fun g => .inr ⟨p,g.symm⟩,fun h => (h.resolve_left (fun q => p ⟨_,q⟩)).2.symm⟩

theorem agree {g : C.Obj} (h : ∀ v, C.Row f i v ↔ C.Row g i v) :
    C.lookup f i=C.lookup g i := by
  have e (w : C.Obj) : C.One f i w ↔ C.One g i w := by
    simp only [One,h]
  rw [C.spec]
  simp only [e]
  exact (C.spec _ _ _).mp rfl

theorem digits_injective : Injective C.digits := by
  intro i j e
  exact C.nums.injective (Subtype.ext e)

theorem add : ∃ g, ∀ j v, C.Row g j v ↔ C.Row f j v ∨ (j=i ∧ v=y) := by
  obtain ⟨z,p⟩ := C.pairs (HeadBackground.base C.core |>.pair (C.digits i) y)
    (HeadBackground.base C.core |>.pair (C.digits i) y)
  obtain ⟨a,m⟩ := C.pairs f z
  obtain ⟨g,u⟩ := C.union a
  have e (t : C.Obj) :
      Mem C.rel t g ↔ Mem C.rel t f ∨ t=(HeadBackground.base C.core).pair (C.digits i) y := by
    rw [u]
    constructor
    · rintro ⟨w,h,q⟩
      rcases (m _).mp h with rfl|rfl
      · exact .inl q
      exact .inr (or_self_iff.mp ((p _).mp q))
    rintro (h|rfl)
    · exact ⟨_,(m _).mpr (.inl rfl),h⟩
    exact ⟨_,(m _).mpr (.inr rfl),(p _).mpr (.inl rfl)⟩
  refine ⟨g,?_⟩
  intro j v
  constructor
  · rintro ⟨w,h,q⟩
    rcases (e _).mp h with t|rfl
    · exact .inl ⟨_,t,q⟩
    have z := q.injective ((HeadBackground.base C.core).pair_spec (C.digits i) y)
    exact .inr ⟨C.digits_injective z.1,z.2⟩
  rintro (⟨w,h,q⟩|⟨rfl,rfl⟩)
  · exact ⟨_,(e _).mpr (.inl h),q⟩
  exact ⟨_,(e _).mpr (.inr rfl),(HeadBackground.base C.core).pair_spec _ _⟩

#print axioms add
end
end Port
end GapStudy.GapNext.Offset
