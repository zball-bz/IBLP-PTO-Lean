/-
Adapted from OneYTruth/Gap/AuxClassHead.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichOmega
/-! Naming the old part and its height, including the case where
neither is represented by a set of the ground model. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

namespace Tower
open SetTree (Obj Expr)

open scoped Classical
noncomputable section
open Thin Reduct

abbrev restriction (M : Obj A → Prop) (i : ℕ) (x y : Subtype M) :=
  SetTree.V A i x.val y.val

structure HeadClass (B : ThreeSort.Model) (A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)) where
  M : Obj A → Prop
  formula : Class (B:=B) M
  trans : ∀ x, M x → ∀ y, SetTree.mem y x → M y
  omega : M (SetTree.omega A)
  model : Head.Model (restriction M)

theorem trans_ground (a o : U B A) (x : Obj A) :
    Head.Trans (V a o) (.inl x) ↔ Head.Trans (SetTree.V A) x := by
  constructor
  · exact fun t y l z m => t (.inl y) l (.inl z) m
  intro t y l z m
  obtain ⟨b,e,rfl⟩ := (pure _ _).mp l
  obtain ⟨c,f,rfl⟩ := (pure _ _).mp m
  exact t b e c f

theorem ord_ground (a o : U B A) (x : Obj A) :
    Head.Ord (V a o) (.inl x) ↔ Head.Ord (SetTree.V A) x := by
  refine and_congr (trans_ground a o x) ⟨fun t y l =>
    (trans_ground a o y).mp (t (.inl y) l),?_⟩
  intro t y l
  obtain ⟨b,e,rfl⟩ := (pure _ _).mp l
  exact (trans_ground a o b).mpr (t b e)

namespace HeadClass

variable (L : HeadClass B A)

def carrier := (classObj L.formula).choose

theorem old (x : U B A) :
    mem x L.carrier ↔ ∃ y, L.M y ∧ x = .inl y := (classObj L.formula).choose_spec _

theorem old_iff (x : Obj A) : mem (.inl x) L.carrier ↔ L.M x := by
  simp [old]

def copy (o : U B A) : Subtype L.M ≃ Old (V L.carrier o) :=
  Equiv.ofBijective (fun x => ⟨.inl x.val,(L.old_iff x.val).mpr x.property⟩) (by
    constructor
    · intro x y e
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
    rintro ⟨x,h⟩
    obtain ⟨y,b,rfl⟩ := (L.old _).mp h
    exact ⟨⟨y,b⟩,rfl⟩)

theorem faithful (o : U B A) (x y : Subtype L.M) :
    Mem (restriction L.M) x y ↔ Mem (part (V L.carrier o)) (L.copy o x) (L.copy o y) := Iff.rfl

theorem tag (o : U B A) (x : Subtype L.M) :
    part (V L.carrier o) 7 (L.copy o x) (L.copy o x) → restriction L.M 7 x x :=
  fun e => Sum.inl.inj e

variable (h : LowCA B)

theorem ordClass : Class (B:=B) (fun z => L.M z ∧ Head.Ord (SetTree.V A) z) :=
  fun t => (L.formula t).and (Simple.of_old t.ordinal)

def height : U B A := (classObj (L.ordClass)).choose

theorem ordinals (z : U B A) : mem z (L.height) ↔
    mem z L.carrier ∧ Head.Ord (V L.carrier (L.height)) z := by
  rw [show mem z (L.height) ↔ _ from (classObj (L.ordClass)).choose_spec z,L.old]
  constructor
  · rintro ⟨x,⟨b,e⟩,rfl⟩
    exact ⟨⟨x,b,rfl⟩,(ord_ground _ _ _).mpr e⟩
  rintro ⟨⟨x,b,rfl⟩,e⟩
  exact ⟨x,⟨b,(ord_ground _ _ _).mp e⟩,rfl⟩

abbrev rel := V L.carrier (L.height)

def head : HeadData (L.rel) where
  base := basic _ _ h
  carrier := L.carrier
  height := L.height
  omega := .inl (SetTree.omega A)
  nameA _ := Iff.rfl
  nameHeight _ := Iff.rfl
  nameOmega _ := Iff.rfl
  old _ := Iff.rfl
  trans := by
    intro x l y m
    obtain ⟨z,k,rfl⟩ := (L.old x).mp l
    obtain ⟨u,b,rfl⟩ := (pure _ _).mp m
    exact (L.old_iff _).mpr (L.trans z k u b)
  least := least _ _ h
  numbers _ := Iff.rfl
  shared := (L.old_iff _).mpr L.omega
  ordinals := L.ordinals
  model := HeadClock.iso_head (L.copy _) (L.faithful _) L.model

#print axioms head
end HeadClass
end
end Tower
end GapStudy.GapNext.Rich

