import GapNext.OffsetBasic

/-! The old head is unchanged by restriction to this carrier. Adapted from Carry/BareGround and WO-PTO-Lean b4dc246, Apache-2.0. -/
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

namespace Region
variable (C : Region V d₀)
open Parse
theorem regular (a : C.Obj) (l : ∃ x, Mem C.rel x a) :
    ∃ z, Mem C.rel z a ∧ ∀ w, Mem C.rel w z → ¬Mem C.rel w a := by
  obtain ⟨x,m⟩ := l
  obtain ⟨z,u,y⟩ := (HeadBackground.base C.head).regular a.val ⟨x.val,m⟩
  exact ⟨⟨z,C.down a _ u⟩,u,fun w => y w.val⟩

theorem basic (p : Formula) (m : Basic true p) : Valid C.rel (fun _ => True) p := by
  intro σ ζ _
  cases m with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact C.ext _ _
  | empty =>
    simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    exact C.omega.1.1.imp fun _ h => h.2
  | pair =>
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,
      update_self,update_of_ne]
    exact C.pairs _ _
  | union =>
    simp (disch := decide) only [unionAx,Thin.bounded,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact C.union _
  | infinity =>
    exact ⟨C.om,(Head.inductive_real 0 (by decide) (by decide)).mpr
      (by rw [update_self]; exact C.omega.1)⟩
  | reg =>
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne]
    exact C.regular _
  | sep m f => exact (real_select f).mpr (C.separate σ ζ m)

def oldIso : Old V ≃ Old C.rel where
  toFun x := ⟨⟨x.val,C.old x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem preserves (x y : Old V) : Mem (part V) x y ↔ Mem (part C.rel) (C.oldIso x) (C.oldIso y) :=
  Iff.rfl

def core : HeadData C.rel where
  base := C.basic
  carrier := C.headSet
  height := C.cap
  omega := C.om
  nameA x := (C.M.nameA x.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : C.Obj => z.val) h⟩
  nameHeight x := (C.M.nameHeight x.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : C.Obj => z.val) h⟩
  nameOmega x := (C.M.nameOmega x.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : C.Obj => z.val) h⟩
  old x := C.M.old x.val
  trans x m y e := C.M.trans x.val m y.val e
  least := C.omega
  numbers x := C.M.numbers x.val
  shared := C.M.shared
  ordinals x := (C.M.ordinals x.val).trans (and_congr Iff.rfl (C.passage.ordinal x).symm)
  model := HeadClock.iso_head C.oldIso C.preserves C.M.model

theorem no_map :
    ¬∃ f, Graph.Surj C.rel f C.om C.cap := by
  rintro ⟨g,m,a⟩
  have whole := (C.passage.onDomain g C.om).mp m
  refine C.M.no ⟨g.val,whole,?_⟩
  intro y
  constructor
  · intro l
    let z : C.Obj := ⟨y,C.down C.cap _ l⟩
    obtain ⟨x,e⟩ := (a z).mp l
    exact ⟨_,(C.passage.entry _ _ _).mp e⟩
  rintro ⟨x,l⟩
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := C.passage.entry_coords (f:=g) l
  exact (a v).mpr ⟨u,(C.passage.entry _ _ _).mpr l⟩

def ground : Ground C.rel :=
  ⟨C.core,HeadClock.iso_ac C.oldIso C.preserves (NatPlus.wObj C.head) C.M.ac,
    HeadClock.iso_hc C.oldIso C.preserves C.M.hc (fun _ h => h),
    HeadClock.iso_vl C.oldIso C.preserves (NatPlus.wObj C.head) C.M.vl,C.no_map⟩

#print axioms ground
end Region
end GapStudy.GapNext.Offset
