/-
The transfer step adapts GeoBridge.lean, GeometricFormula.lean and
Models.lean in OneYTruth/ACA, Phyrion1343/WO-PTO-Lean
b4dc2463930f30eea58652e6055ad94e9380e1be. Apache-2.0.
See ../LICENSE-WO-PTO-Lean. The state here is an actual IBLP diagram.
-/
import IBLPHistory.Runs

namespace GapStudy.History
open IBLP IBLP.WF030 Encodable
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open ThreeSort ThreeSort.Arithmetic
open Geo
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop} {D : (N → Prop) → Prop}
  {X : Diagram} {M : ThreeSort.Model}

theorem internal [Nonempty N] [LinearOrder N] [Zero N] (s : Sound X)
    (h : Transfer standard W P) (A : DefArithmetic W P) (less : W lessIndex = (· < ·)) :
    Valid W (Definable W P) (terminateAx X) ↔
      Induct (Definable W P) (W (indexOf (Forest.full X s).index)) := by
  have eq : standard (indexOf (Forest.full X s).index) = (Forest.computer X).lt :=
    standard_order _
  obtain ⟨B,b,e,f,g⟩ := h.machine (Forest.computer X) A standard_less less eq
    (symbol X) standard_step (Forest.root_pr X) (Forest.sub_pr X)
    (Forest.child_pr X) (Forest.digit_pr X) (Forest.state_pr X)
  change Valid W A.model.set (noLiveSet (startSymbol X) stepIndex) ↔
    Geo.TI A.model (W (indexOf (Forest.full X s).index))
  rw [noLiveSet_iff A.model _ _ (A.bin (Definable₂.rel W P _)),←e,←b.bridge_ti]
  unfold Geo.Terminates
  rw [f,g]
  exact not_congr (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr eq_comm Iff.rfl))

theorem forest_ti [Nonempty N] (s : Sound X) (m : ModelOf numberTruth W D)
    (v : Valid W D (terminateAx X)) :
    Induct D (W (indexOf (Forest.full X s).index)) := by
  intro Y y
  have p := Definable.predicate W Y
  have u : Valid W (Definable W Y) (terminateAx X) := by
    apply (valid_noLiveSet p _ _).mpr
    rintro ⟨Z,z,t⟩
    exact (valid_noLiveSet y _ _).mp v ⟨Z,m.closed y z,t⟩
  have h := m.transfer Y
  obtain ⟨_,_,less,⟨A⟩⟩ := h.arithmetic standard_less (m.ti_with y)
  exact (internal s h A less).mp u Y p

theorem internal_run (s : Sound X) (a : OmegaY.PTO.Gap.SetTree.Arithmetic M.pred
    (Arithmetic.Reals M)) (t : TrueArithmetic M) (v : Terminates M a.raw X) :
    Induct (Arithmetic.Reals M) (M.pred (indexOf (Forest.full X s).index)) := by
  letI := M.num
  exact forest_ti s (truth_model a.model t) (of_no_run a X v)

#print axioms internal
#print axioms forest_ti
#print axioms internal_run
end GapStudy.History
