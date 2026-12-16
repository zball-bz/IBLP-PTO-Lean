/-
Some proof steps adapted from Gap/AuxClassOmega in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareBasic

/-! The inherited old structure is isomorphic to the given one.
No new surjection onto the height is created by taking this union. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Parse
variable {n : ℕ}

namespace Chain
variable (S : Chain V n)

theorem regular (a : S.Obj) (l : ∃ x, Mem S.rel x a) :
    ∃ z, Mem S.rel z a ∧ ∀ w, Mem S.rel w z → ¬Mem S.rel w a := by
  obtain ⟨x,m⟩ := l
  obtain ⟨z,u,y⟩ := (HeadBackground.base S.head).regular a.val ⟨x.val,m⟩
  exact ⟨⟨z,S.down a _ u⟩,u,fun w => y w.val⟩

theorem basic (p : Formula) (m : Basic true p) : Valid S.rel (fun _ => True) p := by
  intro σ ζ _
  cases m with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact S.ext _ _
  | empty =>
    simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    exact S.omega.1.1.imp fun _ h => h.2
  | pair =>
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,
      update_self,update_of_ne]
    exact S.pairs _ _
  | union =>
    simp (disch := decide) only [unionAx,Thin.bounded,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact S.union _
  | infinity =>
    exact ⟨S.om,(Head.inductive_real 0 (by decide) (by decide)).mpr
      (by rw [update_self]; exact S.omega.1)⟩
  | reg =>
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne]
    exact S.regular _
  | sep m f => exact (real_select f).mpr (S.separate σ ζ m)

def oldIso : Old V ≃ Old S.rel where
  toFun x := ⟨⟨x.val,S.old x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem preserves (x y : Old V) : Mem (part V) x y ↔ Mem (part S.rel) (S.oldIso x) (S.oldIso y) :=
  Iff.rfl

def core : HeadData S.rel where
  base := S.basic
  carrier := S.headSet
  height := S.cap
  omega := S.om
  nameA x := (S.M.nameA x.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : S.Obj => z.val) h⟩
  nameHeight x := (S.M.nameHeight x.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : S.Obj => z.val) h⟩
  nameOmega x := (S.M.nameOmega x.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : S.Obj => z.val) h⟩
  old x := S.M.old x.val
  trans x m y e := S.M.trans x.val m y.val e
  least := S.omega
  numbers x := S.M.numbers x.val
  shared := S.M.shared
  ordinals x := (S.M.ordinals x.val).trans (and_congr Iff.rfl (S.passage.ordinal x).symm)
  model := HeadClock.iso_head S.oldIso S.preserves S.M.model

theorem no_map :
    ¬∃ f, Graph.Surj S.rel f S.om S.cap := by
  rintro ⟨g,m,a⟩
  have whole := (S.passage.onDomain g S.om).mp m
  refine S.M.no ⟨g.val,whole,?_⟩
  intro y
  constructor
  · intro l
    let z : S.Obj := ⟨y,S.down S.cap _ l⟩
    obtain ⟨x,e⟩ := (a z).mp l
    exact ⟨_,(S.passage.entry _ _ _).mp e⟩
  rintro ⟨x,l⟩
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := S.passage.entry_coords (f:=g) l
  exact (a v).mpr ⟨u,(S.passage.entry _ _ _).mpr l⟩

def ground : Ground S.rel :=
  ⟨S.core,HeadClock.iso_ac S.oldIso S.preserves (NatPlus.wObj S.head) S.M.ac,
    HeadClock.iso_hc S.oldIso S.preserves S.M.hc (fun _ h => h),
    HeadClock.iso_vl S.oldIso S.preserves (NatPlus.wObj S.head) S.M.vl,S.no_map⟩

end Chain
#print axioms Chain.ground
end OmegaY.PTO.Gap.Thin.Bare.Reglue
