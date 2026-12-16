import GapBridge.ParamTransfer
import GapBridge.GenericSum

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneSum.lean, GOneSumLaw.lean and GOneSumTransfer.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/

namespace OmegaY.PTO.Gap.ParamSum
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Ordinal
open GOneSum (pt partition)
variable (K : ℕ)

abbrev within := BlockSum.within (Fair.Lt K)
abbrev cmp := BlockSum.cmp (Fair.Lt K)

theorem within_pr : PrimrecRel (within K) := by
  have a := Primrec.unpair.comp (Primrec.fst : Primrec (fun z : ℕ × ℕ => z.1))
  exact Fair.Code.uniform_lt K (Primrec.fst.comp a) (Primrec.snd.comp a) Primrec.snd

theorem cmp_pr : PrimrecRel (cmp K) :=
  BlockSum.cmp_pr _ (within_pr K)

theorem lower : b (K+1) < type (cmp K) := by
  apply lt_of_le_of_lt _ (typein_lt_type (cmp K) 0)
  apply (fixed_fair_lub K).2
  rintro _ ⟨r,rfl⟩
  exact BlockSum.block_le _ r

theorem presentation : ∃ P : Presentation, NoSearch P.index ∧ P.lt = cmp K :=
  Power.build _ (cmp_pr K)

theorem proof {A : Presentation} (e : A.lt = cmp K) :
    Proven arithmeticTruth {Param.statement K} A := by
  apply complete
  intro N _ W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  obtain ⟨S,_,_,_,pred⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨L,l⟩ := (m.transfer (fun _ => False)).pr (r:=within K) (within_pr K)
  have eq (r x y : ℕ) : standard L (Nat.pair r x) y ↔ Fair.Lt K r x y := by
    simp [l,within,BlockSum.within]
  exact induction_valid (BlockSum.induction_sum (Fair.Lt K) m S pred ((standard_order A).trans e) l
    (Param.block_induction K m (hyp _ rfl) S L eq))

theorem strong : ∃ P : Presentation, NoSearch P.index ∧
    Proven strongBase {Param.statement K} P ∧ b (K+1) < P.otp := by
  obtain ⟨A,n,e⟩ := presentation K
  obtain ⟨P,s,d,g⟩ := strong_cofinal n (proof K e)
  have a : A.otp = type (cmp K) := by
    cases A
    cases e
    rfl
  exact ⟨P,s,d,(lower K).trans_le (a.symm.le.trans g)⟩

#print axioms lower
#print axioms strong
end OmegaY.PTO.Gap.ParamSum
