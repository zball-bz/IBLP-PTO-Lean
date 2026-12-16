import GapBridge.RowsCuts
import GapBridge.RowsGrid
import GapBridge.RowsBuild
import OneYTruth.Gap.GOneTables

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneTables.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {k : ℕ} {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}


theorem tables (M : Model true k V) (g : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed M.toHeadData A)
    (n : Num V) :
    let H := M.toHeadData
    ∃ (T : Fin 1 → U) (R : Edges H k), Represents H A T R ∧ Restricted H n A R ∧
      ∃ u b, γ H < u ∧ u < b ∧ b < a H ∧
      ∀ p, Allowed n p → PTO.Fits (ofLex p).2 u → R p u b := by
  let H := M.toHeadData
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  let F := g.frame
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  obtain ⟨T,R,rep,rows⟩ := build n (PairGraph.binary H F A law plus times) D h
    (fun B => tail M B n)
  obtain ⟨P⟩ := EdgeCode.projections F A h.zero h.succ law mix
  obtain ⟨_,_,_,_,_,⟨L⟩⟩ := tail M ∅ n
  exact ⟨T,R,rep,rows,starts L rep rows P M.no (HullCatalog.chains rep F h law mix M.hc M.vl M.no)⟩

#print axioms tables
end OmegaY.PTO.Gap.Thin.ParameterRows
