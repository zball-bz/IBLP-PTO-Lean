/-
The RE-to-index argument follows GeoBridge.lean in OneYTruth/ACA,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here the one-step relation
is the original IBLP operation, and the starting graph is constant.
-/
import IBLPHistory.Tree
import OneYTruth.ACA.GeoBridge

namespace GapStudy.History
open IBLP IBLP.WF030 IBLP.Shift Encodable
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open scoped Classical

def diagram (x : ℕ) := (decode (α:=Diagram) x).getD []
@[simp] theorem diagram_encode (u : Diagram) : diagram (encode u) = u := by simp [diagram]
theorem diagram_pr : Primrec diagram := Primrec.option_getD.comp Primrec.decode (Primrec.const [])

def witness (x y i : ℕ) :=
  encode (diagram x) = x ∧ diagram x ≠ [] ∧ encode (op (diagram x) i) = y

def step (x y : ℕ) : Prop := ∃ i, witness x y i

theorem step_input (X : Diagram) (z : ℕ) :
    step (encode X) z ↔ X ≠ [] ∧ ∃ i, encode (op X i)=z := by
  simp [step,witness,exists_and_left]

theorem step_iff (X Y : Diagram) : step (encode X) (encode Y) ↔ Child Y X := by
  rw [step_input,Child]
  exact and_congr Iff.rfl (exists_congr fun _ => encode_injective.eq_iff.trans eq_comm)

theorem witness_pr : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => witness z.1.1 z.1.2 z.2) := by
  have x := Primrec.fst.comp (Primrec.fst (α:=ℕ × ℕ) (β:=ℕ))
  have d := diagram_pr.comp x
  exact (Primrec.eq.comp (Primrec.encode.comp d) x).and
    ((Primrec.eq.comp d (Primrec.const [])).not.and (Primrec.eq.comp
      (Primrec.encode.comp (PR.op_pr.comp d Primrec.snd)) (Primrec.snd.comp Primrec.fst)))

theorem step_re : REPred (fun z : ℕ × ℕ => step z.1 z.2) := by
  have f : Partrec (fun z : ℕ × ℕ =>
      Nat.rfind fun i => Part.some (decide (witness z.1 z.2 i))) :=
    Partrec.rfind witness_pr.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  rintro ⟨i,h⟩
  exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true h).symm,fun _ => trivial⟩

noncomputable def stepIndex := (standard_names step step_re).choose

theorem standard_step : standard stepIndex = step := (standard_names _ step_re).choose_spec

def initial (X : Diagram) (_ y : ℕ) := encode X = y

theorem initial_re (X : Diagram) : REPred (fun z : ℕ × ℕ => initial X z.1 z.2) :=
  (Primrec.eq.comp (Primrec.const (encode X)) (Primrec.snd (α:=ℕ))).computablePred.to_re

noncomputable def initialIndex (X : Diagram) := (standard_names (initial X) (initial_re X)).choose

theorem standard_initial (X : Diagram) : standard (initialIndex X) = initial X :=
  (standard_names _ (initial_re X)).choose_spec

theorem step_lit (X Y : Diagram) : standard stepIndex (encode X) (encode Y) ↔ Child Y X := by
  rw [standard_step,step_iff]

#print axioms step_lit
#print axioms standard_initial
end GapStudy.History
