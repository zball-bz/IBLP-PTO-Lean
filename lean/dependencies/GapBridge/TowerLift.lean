import GapBridge.TowerBlocks
import GapBridge.IterTheorem

/-! A single order with a final point goes strictly past the next
epsilon number. Its induction statement follows by the quantified
iteration principle in the auxiliary arithmetic language. -/
namespace OmegaY.PTO.Gap.Tower
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw Transfer Function
open Power
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} {P : N → Prop}
  {B : RelN} {L Q H C J : ℕ} {f : N → N}

open Ordinal
open scoped Ordinal
variable {Γ : Set Formula} {a : Ordinal.{0}}

theorem above [IsWellOrder ℕ B] (h : a < type B) :
    epsilonAbove a < type (BlockSum.cmp (tower B)) := by
  apply lt_of_le_of_lt _ (typein_lt_type (BlockSum.cmp (tower B)) 0)
  apply nfp_le
  intro n
  have e : (fun z : Ordinal.{0} => ω^z)^[n] (Order.succ a) ≤ type (tower B n) := by
    induction n with
    | zero => exact Order.succ_le_iff.mpr h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (opow_le_opow_right omega0_pos ih).trans (Power.big (tower B n))
  exact e.trans (BlockSum.block_le (tower B) _)

theorem unlock {P Q : Presentation} (h : PrimrecRel P.lt) (pr : Proven arithmeticTruth Γ P)
    (q : Q.lt = BlockSum.cmp (tower P.lt)) (it : iterate ∈ Γ) :
    Proven arithmeticTruth Γ Q := by
  letI := P.wo
  apply complete
  intro N _ W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  obtain ⟨S,_,_,_,pred⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨L,l⟩ := (m.transfer (fun _ => False)).pr (r:=block P.lt) (block_pr h)
  obtain ⟨X,d⟩ := non
  have ti : Induct D (W (indexOf P.index)) := (real_inductionOn _ _ _).mp
    (sound pr base hyp (fun _ => Classical.arbitrary N) (fun _ => X) (fun _ => d))
  exact induction_valid (BlockSum.induction_sum (tower P.lt) m S pred
    ((standard_order Q).trans q) l (all_blocks h m (hyp _ it) (standard_order P) ti l S))

theorem again (it : iterate ∈ Γ) (w : Reach Γ (Order.succ a)) :
    Reach Γ (Order.succ (epsilonAbove a)) := by
  obtain ⟨P,p,_,d,l⟩ := w
  letI := P.wo
  have pr := BlockSum.cmp_pr (tower P.lt) (block_pr p)
  obtain ⟨Q,s,e⟩ := Power.build _ pr
  have u : Q.otp = type (BlockSum.cmp (tower P.lt)) := by cases Q;cases e;rfl
  exact ⟨Q,by rw [e];exact pr,s,unlock p d e it,
    (Order.succ_le_iff.mpr (above (B:=P.lt) (Order.succ_le_iff.mp l))).trans_eq u.symm⟩

theorem finite (it : iterate ∈ Γ) (w : Reach Γ (Order.succ a)) (n : ℕ) :
    Reach Γ (Order.succ (epsilonAbove^[n] a)) := by
  induction n with
  | zero => exact w
  | succ n ih => rw [Function.iterate_succ_apply'];exact again it ih

#print axioms above
#print axioms again
#print axioms finite
end OmegaY.PTO.Gap.Tower
