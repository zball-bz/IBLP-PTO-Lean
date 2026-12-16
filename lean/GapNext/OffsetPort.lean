import GapNext.OffsetLocal

/-! Reusable interface for checking countermodels on any transitive set restriction with the same old head. It does not require exhaustion, a limit, a history or particular clocks. -/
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


structure Port (V : ℕ → U → U → Prop) where
  head : HeadData V
  carrier : U
  trans : Head.Trans V carrier
  old : ∀ x, V 9 x x → Mem V x carrier
  core : HeadData (Narrow.thin V carrier)

def Region.port (C : Region V d₀) : Port V :=
  ⟨C.head,C.carrier,C.trans,fun _ h => C.old h,C.core⟩

namespace Port
variable (C : Port V)
abbrev Obj := Narrow.carrier V C.carrier
abbrev rel := Narrow.thin V C.carrier
abbrev view := Clean.rel C.rel
abbrev outside := Eliminate.relation C.head
abbrev inside := Eliminate.relation C.core
abbrev om := C.core.omega

theorem down (x : C.Obj) (y : U) (e : Mem V y x.val) : Mem V y C.carrier :=
  C.trans _ x.property _ e

theorem omega_eq : C.om.val = C.head.omega :=
  (C.head.nameOmega _).mp ((C.core.nameOmega _).mpr rfl)

def passage : Parse.Passage C.rel V where
  e := ⟨Subtype.val,Subtype.val_injective⟩
  mem _ _ := Iff.rfl
  down x y h := ⟨⟨y,C.down x _ h⟩,rfl⟩
  finite x := by
    constructor
    · intro h b v
      have q : Mem V x.val C.om.val := h C.om C.core.least.1
      rw [C.omega_eq] at q
      exact C.head.least.2 b v _ q
    intro h b v
    have q : Mem V x.val C.om.val := C.omega_eq.symm ▸ h C.head.omega C.head.least.1
    exact C.core.least.2 b v _ q

def oldIso : Old V ≃ Old C.rel where
  toFun x := ⟨⟨x.val,C.old _ x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem preserves (x y : Old V) : Mem (part V) x y ↔ Mem (part C.rel) (C.oldIso x) (C.oldIso y) :=
  Iff.rfl

theorem pairs (x y : C.Obj) : ∃ z, Graph.Double C.rel z x y :=
  (HeadBackground.base C.core).double x y

theorem union (x : C.Obj) : ∃ b, ∀ z, Mem C.rel z b ↔
    ∃ y, Mem C.rel y x ∧ Mem C.rel z y :=
  PacketTower.unionSet C.core x

#print axioms passage
end Port
end GapStudy.GapNext.Offset
