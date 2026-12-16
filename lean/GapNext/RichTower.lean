/-
Adapted from OneYTruth/Gap/AuxTower.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichObjects
/-! A finite extension of the set universe by definable classes.
The additional children at each node form an external finite set.
A node with only ground members is identified with the ground object
when it already exists. No external induction on ground sets is used. -/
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

open Aux.Tower (Tree)
def Normal (x : Tree (Obj A)) :=
  Class (B:=B) x.base ∧ x.kids.toFinset.toList = x.kids ∧
    (x.kids = [] → ¬∃ y, ∀ z, SetTree.mem z y ↔ z ∈ x.base)

inductive OK : Tree (Obj A) → Prop where
  | step (x : Tree (Obj A)) : Normal (B:=B) x →
      (∀ y ∈ x.kids, OK y) → OK x

abbrev Extra (B : ThreeSort.Model) (A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)) :=
  {x : Tree (Obj A) // OK (B:=B) x}

theorem normal (x : Extra B A) : Normal (B:=B) x.val := by
  cases x.property with | step _ p _ => exact p

theorem sub (x : Extra B A) {y : Tree (Obj A)} (e : y ∈ x.val.kids) : OK (B:=B) y := by
  cases x.property with | step _ _ d => exact d y e

abbrev U (B : ThreeSort.Model) (A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)) :=
  Sum (Obj A) (Extra B A)

def base : U B A → Set (Obj A)
  | .inl u => {x | SetTree.mem x u}
  | .inr t => t.val.base

def kids : U B A → Set (Extra B A)
  | .inl _ => ∅
  | .inr t => {x | x.val ∈ t.val.kids}

def mem : U B A → U B A → Prop
  | .inl u,t => u ∈ base t
  | .inr x,t => x ∈ kids t

theorem finite (t : U B A) : (kids t).Finite := by
  cases t with
  | inl => exact Set.finite_empty
  | inr t =>
    exact (t.val.kids.finite_toSet).preimage Subtype.val_injective.injOn

theorem pure (t : U B A) (x : Obj A) :
    mem t (.inl x) ↔ ∃ y, SetTree.mem y x ∧ t = .inl y := by
  cases t <;> simp [mem,base,kids]

theorem ext {x y : U B A} (e : ∀ z, mem z x ↔ mem z y) : x = y := by
  have impossible (x : Obj A) (y : Extra B A)
      (u : ∀ z, mem z (.inl x) ↔ mem z (.inr y)) : False := by
    refine (normal y).2.2 ?_ ⟨x,fun z => u (.inl z)⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z h
    exact (u (.inr ⟨z,sub y h⟩)).mpr h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg _ (SetTree.ext fun z => e (.inl z))
    | inr y => exact (impossible _ _ e).elim
  | inr x =>
    cases y with
    | inl y => exact (impossible _ _ (fun z => (e z).symm)).elim
    | inr y =>
      have a : x.val.base = y.val.base := Set.ext fun z => e (.inl z)
      have b : x.val.kids.toFinset = y.val.kids.toFinset := by
        ext z
        rw [List.mem_toFinset,List.mem_toFinset]
        exact ⟨fun h => (e (.inr ⟨z,sub x h⟩)).mp h,fun h => (e (.inr ⟨z,sub y h⟩)).mpr h⟩
      have c := congrArg Finset.toList b
      rw [(normal x).2.1,(normal y).2.1] at c
      apply congrArg Sum.inr
      apply Subtype.ext
      have eta (t : Tree (Obj A)) : Tree.node t.base t.kids = t := by cases t; rfl
      exact (eta _).symm.trans ((congrArg₂ Tree.node a c).trans (eta _))

#print axioms ext
end
end Tower
end GapStudy.GapNext.Rich

