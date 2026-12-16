import YNext.MultiSolve
import Tiers.Bounds

/-! A vector game in every relevant model suffices for a strict
upper bound. Arithmetic truth is eliminated before measuring the
theory, and the underlying proof programs keep their effectiveness. -/
namespace YNext.Inside.Prices
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Levels Check Bare
open GapStudy GapStudy.History GapStudy.ThreeSort.Local
open IBLP IBLP.WF030
open scoped Classical
noncomputable section
variable {n m : ℕ} {X : Diagram}

def withTruth (n : ℕ) := Window.single n ∪ Bare.ax '' numberTruth

theorem pure {φ : Formula} (e : φ∈withTruth n) : φ.firstOrder := by
  rcases e with e|⟨_,_,rfl⟩
  · exact Window.single_first e
  exact ax_pure _

theorem via_models (s : Sound X)
    (term : ∀ B : Case 1, Window.Supply B.H n → Valid B.W B.Real (terminateAx X)) :
    proves (withTruth n) (Declared.ofFull (History.Forest.full X s)) := by
  apply (proof_iff (fun _ h => pure h) _).mpr
  intro U inst V hyp
  obtain ⟨M⟩ := (base_iff (V:=V)).mp (fun _ h => hyp _ (.inl (.inl h)))
  obtain ⟨K,z,g⟩ := Inside.name M (Reglue.first M)
  have q := (Window.valid K.toHeadData n).mp
    ((TestExtension.valid (TestExtension.agrees M.toHeadData) (Window.orig _)).mp
      (hyp _ (.inl (.inr rfl))))
  have tr : ModelOf numberTruth (Tests (TestExtension.extend M.toHeadData))
      (Reals (TestExtension.extend M.toHeadData)) := by
    refine ⟨g.frame.aca.existsSet,?_⟩
    intro p e
    cases e with
    | number h =>
      rw [Eliminate.tests_eq]
      exact (valid_translation M.toHeadData p).mp (hyp _ (.inr ⟨p,h,rfl⟩))
    | induction => exact g.frame.aca.base _ .induction
    | comp a b => exact g.frame.aca.base _ (.comp a b)
  obtain ⟨A,b,c,d,_⟩ := g.arithmetic
  let B : Case 1 := ⟨U,_,K,z,g,tr,A,b,c,d⟩
  letI : Nonempty (Num B.V) := ⟨B.raw.zero⟩
  have v := History.forest_ti s B.truth (term B q)
  apply (valid_wo M.toHeadData _).mpr
  unfold Holds
  rw [←Eliminate.tests_eq]
  refine ⟨B.linear (History.Forest.full X s),?_⟩
  intro Y h p x _
  exact v Y h (fun i e => p i trivial fun j _ a => e j a) x


theorem witness (s : Sound X)
    (done : ∀ B : Case 1, Window.Supply B.H n →
      ∀ T : Case.Table B, T.good (Arith.diagram B.A X)) :
    ∃ P : Presentation, NoSearch P.index ∧ proves (Window.single n) (Declared.ofFull P)
      ∧ Shift.R X<P.otp ∧ P.otp≤Bare.pto (Window.single n) := by
  have t := via_models (n:=n) s (by
    intro B h
    obtain ⟨T⟩ := Case.table B
    exact T.valid (done B h T))
  obtain ⟨P,u,w,v⟩ := Reglue.larger_in (Γ:=Window.single n) (fun _ h => .inl h)
    (fun _ h => Window.single_first h) (History.Forest.effective s) t
  exact ⟨P,u,w,(History.Forest.dominates s).trans v,(Declared.full_le P).trans (otp_le w)⟩

theorem bound (s : Sound X)
    (done : ∀ B : Case 1, Window.Supply B.H n →
      ∀ T : Case.Table B, T.good (Arith.diagram B.A X)) :
    Shift.R X<Bare.pto (Window.single n) := by
  obtain ⟨_,_,_,v,w⟩ := witness s done
  exact v.trans_le w

theorem strict (s : Sound X) (hn : 0<n)
    (done : ∀ B : Case 1, Window.Supply B.H n →
      ∀ T : Case.Table B, T.good (Arith.diagram B.A X)) :
    Shift.R X<b (n+2) := by
  obtain ⟨_,v,p,q⟩ := Window.interval n hn
  exact (((bound s done).trans_le v).trans_le p).trans q

#print axioms via_models
#print axioms witness
#print axioms strict
end
end YNext.Inside.Prices
