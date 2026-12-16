import Strong.Theory
import JointNext.OldRanks
import OneYTruth.BareGap.Exact
import RealGap.Witness

/-! The common old head and all standard positive block cuts.
The auxiliary clock needs ordinary standard labels for its finitely
many phases. Their construction never uses arithmetic truth. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
noncomputable section

structure Scene where
  U : Type
  V : ℕ → U → U → Prop
  M : Bare.Ground V
  global : ∀ n, Global M.toHeadData (n+1)

namespace Scene
variable (B : Scene)
abbrev H := B.M.toHeadData
abbrev O := Old B.V
abbrev N := Reduct.Num B.V
abbrev rel := part B.V
abbrev number := OldInduction.old B.H
abbrev ω := NatPlus.wObj B.H

def tag (i : ℕ) : B.N :=
  ⟨_,(Check.in_omega B.H i).choose_spec.2⟩

theorem tagAt (i : ℕ) : Check.NatAt B.V i (B.tag i).val :=
  (Check.in_omega B.H i).choose_spec.1

theorem tag_inj : Function.Injective B.tag := by
  have ne (i j : ℕ) (l : i<j) : B.tag i≠B.tag j := by
    intro e
    have h := HeadClock.num_mem B.H (B.tagAt i) (B.tagAt j) l
    rw [e] at h
    exact Canonical.irreflexive B.H _ h
  intro i j e
  exact le_antisymm (le_of_not_gt (fun t => ne _ _ t e.symm)) (le_of_not_gt (fun t => ne _ _ t e))

instance inhabited : Nonempty B.U := ⟨B.M.omega⟩
instance numberInhabited : Nonempty B.N := Joint.Old.numbers B.H
instance oldInhabited : Nonempty B.O := ⟨B.ω⟩
end Scene
#print axioms Scene.tag_inj
end
end GapStudy.GapNext.StrongUpper
