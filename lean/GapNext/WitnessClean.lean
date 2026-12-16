import GapNext.LabelsAnswer

/-! Normalize the arbitrary off-diagonal interpretations of marker symbols. Every resulting atomic predicate is a bounded query in the containing structure. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Clean
def rel (V : ℕ → U → U → Prop) (i : ℕ) (x y : U) : Prop :=
  if i=0 then Mem V x y else if i=1 ∨ i=3 ∨ i=5 ∨ i=7 ∨ i=9 then V i x x else False

def head (H : HeadData V) : HeadData (rel V) where
  base := by
    intro p h σ ζ _
    have b : Matrix false p := by
      cases h with
      | sep m e => exact HeadClock.matrix_head (.basic (.sep (HeadBackground.weaken m) e))
      | _ => first
        | exact HeadClock.matrix_head (.basic .ext)
        | exact HeadClock.matrix_head (.basic .empty)
        | exact HeadClock.matrix_head (.basic .pair)
        | exact HeadClock.matrix_head (.basic .union)
        | exact HeadClock.matrix_head (.basic .infinity)
        | exact HeadClock.matrix_head (.basic .reg)
    have y := HeadClock.equivalent (V:=V) (T:=rel V) b (Equiv.refl _) (fun _ _ => Iff.rfl) σ
    have l : EdgeCode.Sat (rel V) p σ := y.mp
      (H.base _ h σ (fun _ _ => False) (fun _ => trivial))
    exact (p.forget_real b.first _ _ (fun _ => False) σ ζ).mpr
      ((p.forget_real b.first _ (fun _ => True) (fun _ => False) σ (fun _ _ => False)).mp l)
  carrier := H.carrier
  height := H.height
  omega := H.omega
  nameA := H.nameA
  nameHeight := H.nameHeight
  nameOmega := H.nameOmega
  old := H.old
  trans := H.trans
  least := H.least
  numbers := H.numbers
  shared := H.shared
  ordinals := H.ordinals
  model := HeadClock.iso_head (V:=part V) (T:=part (rel V)) (Equiv.refl (Old V)) (fun _ _ => Iff.rfl) H.model

def ground (M : Ground V) : Ground (rel V) :=
  ⟨head M.toHeadData,
    HeadClock.iso_ac (V:=part V) (T:=part (rel V)) (Equiv.refl (Old V)) (fun _ _ => Iff.rfl) (NatPlus.wObj M.toHeadData) M.ac,
    HeadClock.iso_hc (V:=part V) (T:=part (rel V)) (Equiv.refl (Old V)) (fun _ _ => Iff.rfl) M.hc (fun _ h => h),
    HeadClock.iso_vl (V:=part V) (T:=part (rel V)) (Equiv.refl (Old V)) (fun _ _ => Iff.rfl) (NatPlus.wObj M.toHeadData) M.vl,M.no⟩

theorem layers (H : HeadData V) (L : RealGap.Layers H) : RealGap.Layers (head H) := by
  refine ⟨HeadClock.iso_vl (V:=V) (T:=rel V) (Equiv.refl U) (fun _ _ => Iff.rfl) H.omega L.1,?_,L.2.2⟩
  intro i w
  obtain ⟨f,d,r⟩ := L.2.1 i w
  refine ⟨f,d,?_⟩
  have h := Truth.history_absolute (head H) H (Function.Embedding.refl U)
    (fun _ _ => Iff.rfl) (fun _ x _ => ⟨x,rfl⟩) rfl i f d
  exact h.mpr r

theorem reads (H : HeadData V) : Eliminate.relation (head H)=Eliminate.relation H := by
  funext t x y
  let σ := fun i : ℕ => if i=0 then NatPlus.wObj H else if i=1 then OldInduction.old H x else
    OldInduction.old H y
  have e := HeadClock.equivalent (V:=part V) (T:=part (rel V)) ((BareRun.formula t).small 0 1 2)
    (Equiv.refl (Old V)) (fun _ _ => Iff.rfl) σ
  rw [EdgeCode.Sat,(BareRun.formula t).read,EdgeCode.Sat,(BareRun.formula t).read] at e
  exact propext e.symm

#print axioms layers
#print axioms reads
end Clean
end GapStudy.GapNext.Ceiling
