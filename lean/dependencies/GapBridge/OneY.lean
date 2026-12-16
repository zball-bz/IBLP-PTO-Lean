import GapBridge.SingleProgram
import GapBridge.Full
import OneYTruth.ACA

/-! Exact WO ordinals of the two original one-Y singleton schemes.
In particular uniformG is a numerically indexed family of single
sentences, distinct from the uniform native Gap theories. -/
namespace OmegaY.PTO.Gap.SingleLayer
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open Ordinal

theorem exact_sentence {P : ℕ → Presentation} {H : ℕ → Formula} (n : ℕ)
    (pr : PrimrecRel (P n).lt) (upper : Realized H P)
    (lower : Proven arithmeticTruth {H n} (P n)) :
    woPTO aca₀ {H n} = epsilonAbove (P n).otp ∧
    woPTO strongBase {H n} = epsilonAbove (P n).otp := by
  apply Power.exact_types (Power.first_above pr lower)
  rintro _ ⟨T,p,rfl⟩
  apply obstruction pa_correct (omega_otp (P n)) T p
  rintro M _ e
  rw [Set.mem_singleton_iff.mp e]
  exact upper M _ le_rfl

theorem geometric (n : ℕ) :
    woPTO aca₀ {uniformG n} = epsilonAbove (seedRank (n+2)) ∧
    woPTO strongBase {uniformG n} = epsilonAbove (seedRank (n+2)) := by
  rw [←geom_otp n]
  apply exact_sentence (H:=uniformG) (P:=geom) _ (primrec_geomComparator (n+1))
  · exact fun M k l => (uniformG_eq M.sound _ k).mpr (geom_realized M k l)
  apply complete
  intro N i W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  exact induction_valid (m.geometric_ti n
    ((uniformG_eq (m.transfer (fun _ => False)) _ n).mp (hyp _ rfl)))

theorem pair_layer (n : ℕ) :
    woPTO aca₀ {uniformF n} = epsilonAbove (kappa (n+1)) ∧
    woPTO strongBase {uniformF n} = epsilonAbove (kappa (n+1)) := by
  rw [←pair_type n]
  apply exact_sentence (H:=uniformF) (P:=pair) _ (Sparse.Code.primrec_lt (Nat.succ_pos n))
  · exact fun M k l => (uniformF_eq M.sound _ k).mpr (pair_realized M k l)
  apply complete
  intro N i W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  exact induction_valid (m.reflection_ti n
    ((uniformF_eq (m.transfer (fun _ => False)) _ n).mp (hyp _ rfl)))

theorem three_suprema :
    (⨆ n, woPTO aca₀ {uniformF n}) = type OneY.Numeric.GeneratedLt ∧
    (⨆ n, woPTO aca₀ {uniformG n}) = type OneY.Numeric.GeneratedLt ∧
    (⨆ n, woPTO aca₀ {Sentence.scheme 1 n}) = type OneY.Numeric.GeneratedLt := by
  refine ⟨?_,?_,(Single.fixed 0).ciSup_eq.trans rank_calibration.2⟩
  · simpa only [(pair_layer _).1] using! epsilon_lub.ciSup_eq
  · simpa only [(geometric _).1,geom_otp] using! geom_epsilon_lub.ciSup_eq

theorem universal_over_sum (K : ℕ) :
    woPTO aca₀ {wo (Fair.Sum.presentation K).index}=woPTO aca₀ {Dynamic.allBands K} := by
  rw [(Power.single_WO _ (show PrimrecRel (Fair.Sum.presentation K).lt from
    Fair.Code.sequence_pr K)).1,Dynamic.sum_type,(Dynamic.full_exact K).1]

#print axioms geometric
#print axioms pair_layer
#print axioms three_suprema
#print axioms universal_over_sum
end OmegaY.PTO.Gap.SingleLayer
