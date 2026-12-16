/-
Proofs adapted from BareGap/Supply, BareGap/Cuts and BareGap/Answers in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Use only a strict history up to the next ω offset.
-/
import Carry.OpenTop

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}

structure Enough (H : HeadData V) (A : Raw (Tests V)) (k : ℕ) where
  rel : Edges H (k+2)
  rows : Window (k+1) A rel (fee H k)
  read : Search.Query H rel
  p : Axis H
  E : Axis H
  lo : γ H < p
  mid : p < E
  hi : E < a H
  init : rel (fee H k) p E
  coded : letI := numOrder H
          ∀ (b : Axis H) (u : Prices H (k+2)), (∀ i, ValidDigit H ((ofLex u).2 i)) →
            ∀ (n : Num V) (f : Tuple n (Axis H)), TupleCode.Coded H n f →
              DiagramCode.Coded A n (table rel b u f)

theorem initial_rows (M : Ground V) (supply : OmegaCut M.toHeadData k)
    (F : Frame V (fun _ => True)) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed M.toHeadData A) :
    Nonempty (Enough M.toHeadData A k) := by
  let H := M.toHeadData
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let P := PairGraph.binary H F A law plus times
  obtain ⟨R,rows,search,least⟩ := omega_rows P D h supply
  obtain ⟨proj⟩ := EdgeCode.projections F A h.zero h.succ law mix
  obtain ⟨listing⟩ := HullCatalog.listings H M.hc M.vl
  have chains := Search.chain P D h search ⟨listing,proj,M.no⟩ F M.hc
  obtain ⟨L⟩ := chains _ (gamma_lt H)
  obtain ⟨p,zp,hp⟩ := L.cut A proj M.no
  obtain ⟨K⟩ := chains p hp.lt
  obtain ⟨E,pE,hE⟩ := K.cut A proj M.no
  exact ⟨⟨R,rows,search,p,E,zp,pE,hE.lt,
    (agreement rows hE (least _ hE.lt) _ le_rfl p pE).mpr
      (initial rows hp (least _ hp.lt) _ le_rfl (charge_ok _ _ _) (charge_fit fun _ => zp.le)),
    Bits.code F h law mix P search⟩⟩

#print axioms initial_rows
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
