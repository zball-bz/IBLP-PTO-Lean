import GapNext.IterateSolution

/-! An ordinary auxiliary solution supplies a standard-number placement of every finite global bare theory, through the existing packed program. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Ordinary
open Aux Aux.Joint
variable {r : ℕ}
open Ordinal
open scoped Ordinal
noncomputable section

theorem chosen (S : Signature 0 r 3) : Aux.Joint.Sparse.StepModel (model (result S)) S := by
  refine ⟨normal _,?_,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  intro p h
  change Aux.Joint.Sparse.StepAx S p at h
  cases h with
  | basic m => exact (normal _).sat _ m
  | bounded _ _ _ _ e l => exact collection e l
  | supplied i => exact fun v _ => recursion S i v
  | repeatAt i =>
    intro v
    rw [Aux.Joint.Sparse.again,F.ex_ord]
    obtain ⟨a,t⟩ := later (v.ord 4)
    refine ⟨a,(F.holds_both _ _ _ _).mpr ⟨?_,recursion S i _⟩⟩
    simpa only [Aux.Frame.holds,Aux.Frame.atom,update_self,
      update_of_ne (by decide : 4≠0),model] using t

theorem placed (n : ℕ) :
    Placed (n+2) standard (ThreeSort.Arithmetic.Reals ThreeSort.Arithmetic.ordinary) := by
  obtain ⟨c,h⟩ := Packed.codes n
  exact (Aux.Joint.Sparse.fork (chosen (Aux.Joint.Sparse.program c)) h).elim id
    HeadClock.Segment.Assembly.realize

#print axioms placed
end
end Ordinary
end GapStudy.GapNext.Iterate
