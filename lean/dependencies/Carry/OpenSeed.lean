/-
Proofs adapted from BareGap/Read in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Start the numerical board at the fee ω. The internal natural numbers provide all smaller, ordered costs.
-/
import Carry.OpenStart

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}


open Enumeration
open OneY.PairPTO.ACA.Geo.Mixed (Launch)
namespace Enough
variable (W : Enough H A k) (C : Arithmetic H A) (e : Num V ≃ Set.Iic W.E) {g : Old V}

theorem portfolio (list : Lists H g.val e) :
    letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    Nonempty (Launch (W.ledger C e list)) := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  obtain ⟨a,ea⟩ := e.surjective ⟨γ H,(W.lo.trans W.mid).le⟩
  obtain ⟨x,hx⟩ := e.surjective ⟨W.p,W.mid.le⟩
  obtain ⟨y,hy⟩ := e.surjective ⟨W.E,show W.E ≤ W.E from le_rfl⟩
  have val : (e a).val = γ H := congrArg Subtype.val ea
  refine ⟨⟨a,x,y,?_,?_,?_,?_,?_⟩⟩
  · change (e a).val < (e x).val
    rw [ea,hx];exact W.lo
  · change (e x).val < (e y).val
    rw [hx,hy];exact W.mid
  · change W.rel (charge (k+1) (headBand k) (e a).val) (e x).val (e y).val
    rw [ea,hx,hy];exact W.init
  · intro i neq
    change W.rel (charge (k+1) i.castSucc (e x).val) (e x).val (e y).val
    rw [hx,hy]
    have l : i.castSucc < headBand k := (show i < Fin.last k from lt_of_le_of_ne (Fin.le_last i) neq)
    exact W.rows.weaken W.hi W.init (charge_lower (.inl l)).le (charge_ok _ _ _)
      (charge_fit fun _ => le_rfl)
  intro d
  have n : Point H {nat} (number H) := GOneRead.number_point
    (i:=id) (Eval.number H (.inl rfl))
  obtain ⟨v,p⟩ := GOneRead.to_code C.names.frame C.nums C.digits W.hi list n
    (fun i => ((number_lt H i).trans (W.lo.trans W.mid)).le) d
  refine ⟨v,?_,?_⟩
  · intro i j l m
    change GOneRead.labels A e v i < GOneRead.labels A e v j
    rw [p _ (l.trans m),p _ m];exact l
  intro i l
  change GOneRead.labels A e v i < (e a).val
  rw [val,p _ l];exact number_lt H i

end Enough
#print axioms Enough.portfolio
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
