import GapNext.OpenTransfer
import GapNext.JointPlacement

/-! A family of bounded schedules suffices for the open model. It is never
postulated that an entire second-block schedule is readable in the source. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open Reduct Thin Bare Bare.Reglue HeadClock HeadClock.Windowed
open HeadClock.NameEval HeadClock.NameEval.Schedule
open GapStudy.RealGap
variable {U : Type} {V : ℕ → U → U → Prop} (K : Bare.Ground V)

def BoundedSchedules :=
  ∀ b : Limit K.toHeadData, ∃ R : Schedule.History 0 (Windowed.source K), Clips.Solution b R

theorem direct (h : BoundedSchedules K) (l : RankTransfer.Placement K.toHeadData M.pred
      (Arithmetic.Reals M)) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (N : Bare.Ground V), Layers N.toHeadData ∧
      Nonempty (RankTransfer.Placement N.toHeadData M.pred (Arithmetic.Reals M)) := by
  have e (b : Limit K.toHeadData) : Nonempty (Patch K b) := by
    obtain ⟨R,w⟩ := h b
    exact patch w
  let F : Windowed.Diagram K := fun b => Classical.choice (e b)
  exact ⟨_,_,F.ground,F.layers,⟨F.placed l⟩⟩

theorem glue (h : BoundedSchedules K) (l : RankTransfer.Placement K.toHeadData M.pred
    (Arithmetic.Reals M)) : OpenPlacement M := by
  obtain ⟨U,V,N,e,t⟩ := direct K h l
  obtain ⟨r,n,_⟩ := Check.in_omega N.toHeadData 1
  exact ⟨_,_,N,(one_instance N (n:=0) n).2.1.mpr ((two_blocks N n).mpr e).1,t⟩

#print axioms direct
#print axioms glue
end GapStudy.GapNext.Weak

