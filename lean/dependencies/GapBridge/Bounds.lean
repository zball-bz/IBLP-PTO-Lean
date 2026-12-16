import GapBridge.Seven
import GapBridge.ParamSum
import GapBridge.Read

/-!
# Pointwise interleaving in the original thin language

All dimensions here refer to the fixed upstream theories. The witness
uses the arithmetic elimination theorem, so its actual program index may
differ from the explicit sum. No hypotheses concerning iBLP are used.
The reduction follows the primitive-program transfer in
OneYTruth/Gap/GOneTransfer.lean and OneYTruth/Gap/GOne.lean from
Phyrion1343/WO-PTO-Lean at e198ad45ffc3c8cc697eee354471cd58da20998b,
Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct

theorem block_witness (k : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ proves k (Declared.ofFull P) ∧ b (k+2) < P.otp := by
  obtain ⟨P,ns,d,g⟩ := ParamSum.strong (k+1)
  have w : Derives outer (Defined.axioms true k) (tr (strongWO P.index)) :=
    Reduct.lift (Δ:={Param.statement (k+1)}) d (by
      intro q h
      rw [Set.mem_singleton_iff.mp h]
      exact uniform_tables k)
  exact ⟨P,ns,(proves_iff _ _).mpr (Declared.accepts P (Reduct.same_program w)),g⟩

theorem strong_lower (i : ℕ) : b (i+2) < programPTO (fun P => NoSearch P.index) i := by
  obtain ⟨P,h,p,l⟩ := block_witness i
  have bd : BddAbove (selected (fun Q => NoSearch Q.index) i) := by
    refine ⟨pto i,?_⟩
    rintro _ ⟨Q,_,q,rfl⟩
    exact (Declared.full_le Q).trans (rank_le q)
  exact l.trans_le (le_csSup bd ⟨P,h,p,rfl⟩)

theorem strict_lower (i : ℕ) : b (i+2) < pto i :=
  (strong_lower i).trans_le (program_le _ _)

theorem strict_bounds (d : ℕ) (hd : 0 < d) :
    b (d+1) < G d hd ∧ G d hd ≤ mu (d+1) 7 ∧ mu (d+1) 7 < b (d+2) := by
  refine ⟨?_,FiniteBound.upper_dim d hd⟩
  cases d with
  | zero => omega
  | succ k => exact strict_lower k

theorem pto_strictMono : StrictMono pto :=
  strictMono_nat_of_lt_succ fun i => (FiniteBound.strict i).trans (strict_lower (i+1))

theorem G_strictMono : StrictMono (fun d : {d : ℕ // 0 < d} => G d.val d.property) := by
  intro x y h
  apply pto_strictMono
  change x.val < y.val at h
  have := x.property
  omega

theorem primitive_interleaving (i : ℕ) :
    b (i+2) < programPTO (fun P => NoSearch P.index) i ∧
    programPTO (fun P => NoSearch P.index) i ≤ pto i ∧
    pto i ≤ mu (i+2) 7 ∧ pto i < b (i+3) :=
  ⟨strong_lower i,program_le _ _,FiniteBound.upper i,FiniteBound.strict i⟩

#print axioms uniform_tables
#print axioms block_witness
#print axioms strict_bounds
#print axioms G_strictMono
#print axioms primitive_interleaving
end OmegaY.PTO.Gap.Original
