import GapNext.JointBasic

/-! The old carrier is isomorphic to each window's carrier. The inclusion of every
window preserves arbitrary internal syntax and all certified histories. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open Bare Bare.Reglue
variable {K : Ground V}
namespace Diagram
variable (F : Diagram K) {b c d : Limit K.toHeadData}
noncomputable section

theorem transitive (b : Limit K.toHeadData) (x : (F b).S.Obj) :
    Head.Trans (F b).P x ↔ Head.Trans F.rel (F.put b x) := by
  constructor
  · intro h y s z t
    obtain ⟨v,l,rfl⟩ := (F.members b _ _).mp s
    obtain ⟨w,m,rfl⟩ := (F.members b _ _).mp t
    exact (F.mem _ _ _).mp (h _ l _ m)
  exact fun h _ m _ n => (F.mem _ _ _).mpr
    (h _ ((F.mem _ _ _).mp m) _ ((F.mem _ _ _).mp n))

theorem ordinal (b : Limit K.toHeadData) (x : (F b).S.Obj) :
    Head.Ord (F b).P x ↔ Head.Ord F.rel (F.put b x) := by
  refine and_congr (F.transitive b x) ⟨?_,?_⟩
  · intro h y m
    obtain ⟨v,l,rfl⟩ := (F.members b _ _).mp m
    exact (F.transitive _ _).mp (h _ l)
  exact fun h _ m => (F.transitive _ _).mpr (h _ ((F.mem _ _ _).mp m))

theorem old_iff (b : Limit K.toHeadData) (x : (F b).S.Obj) :
    (F b).P 9 x x ↔ F.E (F.put b x) F.carrier := by
  rw [←F.body b]
  exact ((F b).M.head.old x).trans (F.mem b _ _)

def old (b : Limit K.toHeadData) : Old (F b).P ≃ Old F.rel :=
  Equiv.ofBijective (fun x => ⟨F.put b x.val,(F.old_iff b _).mp x.property⟩) (by
    constructor
    · intro x y e
      exact Subtype.ext (F.inject b (congrArg Subtype.val e))
    rintro ⟨x,h⟩
    change F.E x F.carrier at h
    rw [←F.body b] at h
    obtain ⟨y,m,rfl⟩ := (F.members b _ _).mp h
    exact ⟨⟨_,((F b).M.head.old _).mpr m⟩,rfl⟩)

theorem faithfulOld (b : Limit K.toHeadData) (x y : Old (F b).P) :
    Mem (part (F b).P) x y ↔ Mem (part F.rel) (F.old b x) (F.old b y) :=
  F.mem b _ _

theorem height_iff (x : F.Obj) :
    Mem F.rel x F.height ↔ F.rel 9 x x ∧ Head.Ord F.rel x := by
  obtain ⟨b,v,rfl⟩ := F.represented x
  rw [←F.ht b]
  exact (F.mem b _ _).symm.trans (((F b).M.head.ordinals _).trans
    (and_congr (F.old_iff b _) (F.ordinal b _)))

def head : HeadData F.rel where
  base := F.basic
  carrier := F.carrier
  height := F.height
  omega := F.omega
  nameA _ := Iff.rfl
  nameHeight _ := Iff.rfl
  nameOmega _ := Iff.rfl
  old _ := Iff.rfl
  trans := (F.transitive (start K) _).mp (F (start K)).M.head.trans
  least := F.least
  numbers _ := Iff.rfl
  shared := (F.old_iff (start K) _).mp (F (start K)).M.head.shared
  ordinals := F.height_iff
  model := iso_head (F.old (start K)) (F.faithfulOld _) (F (start K)).M.head.model

def window (b : Limit K.toHeadData) : Parse.Window (F b).P F.rel where
  toPassage := Parse.Bound.passage (F b).M.head F.head (F.emb b) (F.faithful b)
    (F.preimage b) (F.om b)
  read := Parse.well_preimage (F b).M.head F.head (F.emb b) (F.faithful b)
    (F.preimage b) (F.om b)
  nums := by
    intro n m
    have l : F.E n F.omega := m _ F.least.1
    rw [←F.om b] at l
    exact F.down _ _ _ l

#print axioms head
#print axioms window
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

