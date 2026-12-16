import GapNext.OffsetPort

/-! The number isomorphism and the placement back to the original model depend only on the inclusion of the old head. Adapted from Carry/BareBack and WO-PTO-Lean b4dc246, Apache-2.0. -/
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
def nums : Num V ≃ Num C.rel where
  toFun x := ⟨⟨x.val,C.old _ (C.head.num_old x)⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem reads (t : ℕ) (x y : Num V) :
    Eliminate.relation C.core t (C.nums x) (C.nums y) ↔ Eliminate.relation C.head t x y := by
  let σ : ℕ → Old V := fun i =>
    if i=0 then NatPlus.wObj C.head else if i=1 then OldInduction.old C.head x else
      OldInduction.old C.head y
  have e := HeadClock.equivalent ((BareRun.formula t).small 0 1 2) C.oldIso C.preserves σ
  rw [EdgeCode.Sat,(BareRun.formula t).read,EdgeCode.Sat,(BareRun.formula t).read] at e
  have g : C.oldIso (NatPlus.wObj C.head)=NatPlus.wObj C.core :=
    Subtype.ext (Subtype.ext C.omega_eq.symm)
  simp only [comp_apply,σ,if_true,if_false,reduceCtorEq,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,g] at e
  exact e.symm

noncomputable def placement :
    RankTransfer.Placement C.core (Eliminate.relation C.head) (Reals V) where
  B := HeadBackground.outer C.head (Equiv.refl _)
  e := C.nums
  agree := C.reads
  map := fun x => x.val.val
  mem _ _ := Iff.rfl
  nums _ := rfl
  pair x y z h := (HeadBackground.base C.head).pair_eq
    ((C.passage.pair z.val x.val y.val).mp ((Image.pair_part C.core _ _ _).mp h))
  down x y h :=
    ⟨C.oldIso ⟨x,C.head.closed y.property h⟩,rfl⟩
  source _ h := HeadBackground.represents C.head (Equiv.refl _) h

theorem back {Q : Declared.Order} (h : Holds C.core Q) : Holds C.head Q := pull C.placement h


#print axioms placement
end Port
end GapStudy.GapNext.Offset
