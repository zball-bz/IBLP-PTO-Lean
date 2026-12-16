import GapNext.JPR

/-! A primitive comparison for the forest of transcripts. Each root starts
at the same fixed table. The root's rank already dominates the round rank. -/
namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.Window.Relax OneY.PairPTO.Window.Relax.Serial
open OneY.PairPTO.Window.Relax.Priority
open Ordinal
variable {d m n j i k x y z t a l s c u : ℕ} {D E F : Scores}


open OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OmegaY.PTO.Gap

theorem family (s : ℕ) : Presentation.Uniform (fun _ => Transcript.compOrder s) :=
  PrimrecPred.comp (Transcript.comp_pr s) Primrec.snd

noncomputable def presentation (s : ℕ) := Presentation.family
  (fun _ => Transcript.compOrder s) (family s) (fun _ => Transcript.ordered s) 0

theorem no_search (s : ℕ) : NoSearch (presentation s).index :=
  Presentation.family_noSearch _ _ _ _

noncomputable def relation (s : ℕ) := indexOf (presentation s).index
theorem order_eq (s : ℕ) : standard (relation s)= Transcript.compOrder s :=
  standard_order (presentation s)

theorem strict (s : ℕ) : rank s < (presentation s).otp := by
  let a := Transcript.gets s 0
  have eq : rank s=a.rank :=
    shiftRank (Serial.raw_eq 1).symm (SpineOrder.acc s) a
  rw [eq]
  exact (Serial.branch 2).rank_lt_sum (Transcript.basis s) (Transcript.gets s) 0

#print axioms no_search
#print axioms strict
end GapStudy.GapNext.SpineOrder

