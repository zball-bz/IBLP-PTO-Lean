import GapBridge.IterModel

/-! The arithmetic iteration sentence is a theorem of the original
thin models, with no extra axiom about a hierarchy of jumps. -/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct

theorem iterate_predicates (i : ℕ) :
    Derives outer (Defined.axioms true i) (tr Gap.Tower.iterate) := by
  apply Defined.proof_iff.mpr
  intro U _ V M g
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  let F := g.frame
  let H := M.toHeadData
  letI := _root_.OmegaY.PTO.Gap.Thin.Canonical.numOrder H
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  intro ρ η _
  exact (Gap.Tower.real_iteration A).mpr (Thin.Tower.iterates M F
    (PairGraph.binary H F A law plus times) h)

#print axioms iterate_predicates
end OmegaY.PTO.Gap.Original
