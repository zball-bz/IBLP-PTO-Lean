import GapBridge.UniformModel
import GapBridge.Bounds
import OneYTruth.Gap.BandJump

/-!
# External fragments, one uniform sentence, and the original thin theory
The single quantified axiom refers to an internal band bound, which can
be a nonstandard number in the arithmetic model.
-/
namespace OmegaY.PTO.Gap.Dynamic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open Ordinal
open scoped Ordinal

theorem sum_type (K : ℕ) : (Fair.Sum.presentation K).otp = b (K+1) :=
  (Fair.Sum.exact_type K).trans (Final.scale_eq seven K)

theorem upper (K : ℕ) :
    epsilonAbove (b (K+1)) ∈ upperBounds (spectrum aca₀ {Param.statement K}) := by
  have le : ω ≤ b (K+1) := (omega_otp (Fair.Sum.presentation K)).trans_eq (sum_type K)
  rintro _ ⟨T,p,rfl⟩
  apply obstruction pa_correct le T p
  rintro M _ e
  rw [Set.mem_singleton_iff.mp e]
  letI := M.inhabited
  have model : ModelOf numberTruth M.W (Definable M.W M.P) :=
    ⟨⟨M.P,Definable.predicate _ _⟩,base_valid truth_correct M le⟩
  obtain ⟨A,_⟩ := (Sentence.raw_of_truth model).raw
  exact realized M.sound A (standard_order (Fair.Sum.presentation K))
    (M.small _ (presented_ranked _ (sum_type K).le))

theorem reaches (K : ℕ) :
    Power.Reach {Param.statement K} (Order.succ (b (K+1))) := by
  obtain ⟨Q,n,e⟩ := ParamSum.presentation K
  refine ⟨Q,by rw [e];exact ParamSum.cmp_pr K,n,ParamSum.proof K e,?_⟩
  have q : Q.otp = type (ParamSum.cmp K) := by
    cases Q
    cases e
    rfl
  exact (Order.succ_le_iff.mpr (ParamSum.lower K)).trans_eq q.symm

theorem exact_uniform (K : ℕ) :
    woPTO aca₀ {Param.statement K} = epsilonAbove (b (K+1)) ∧
    woPTO strongBase {Param.statement K} = epsilonAbove (b (K+1)) :=
  Power.exact_types (reaches K) (upper K)

theorem matching (k r : ℕ) {Γ : Set Formula}
    (last : Sentence.scheme (k+1) r ∈ Γ) (sub : Γ ⊆ Single.upto (k+1) r) :
    woPTO aca₀ Γ = epsilonAbove (mu (k+1) (r+1)) ∧
    woPTO strongBase Γ = epsilonAbove (mu (k+1) (r+1)) := by
  rw [← Fair.type_eq_mu]
  have a := Power.reach_fair (k+1) r
  obtain ⟨P,f,t,p,g⟩ := a
  apply Power.exact_types ⟨P,f,t,Derives.mono p (Set.singleton_subset_iff.mpr last),g⟩
  rintro _ ⟨Q,d,rfl⟩
  exact Single.cap sub d

theorem singleton_eq_prefix (k r : ℕ) :
    woPTO aca₀ {Sentence.scheme (k+1) r} = woPTO aca₀ (Single.upto (k+1) r) := by
  rw [(Power.exactly_one _ _).1,(matching k r (Γ:=Single.upto (k+1) r) ⟨_,le_rfl,rfl⟩ Set.Subset.rfl).1]

theorem sup_external (k : ℕ) :
    (⨆ n, epsilonAbove (mu (k+1) (n+1))) = b (k+2) := by
  have e := (Single.fixed k).ciSup_eq
  simpa only [(Power.exactly_one _ _).1] using e

theorem strict (k : ℕ) :
    (⨆ n, woPTO aca₀ {Sentence.scheme (k+1) n}) <
    woPTO aca₀ {Param.statement (k+1)} := by
  rw [(Single.fixed k).ciSup_eq,(exact_uniform _).1]
  exact epsilonAbove_lt _

#print axioms exact_uniform
#print axioms matching
#print axioms singleton_eq_prefix
#print axioms sup_external
#print axioms strict
end OmegaY.PTO.Gap.Dynamic

namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open Thin Reduct

theorem push (i : ℕ) (P : Presentation) (_n : NoSearch P.index)
    (p : Proven strongBase {Param.statement (i+1)} P) :
    proves i (Declared.ofFull P) := by
  have w : Derives outer (Defined.axioms true i) (tr (strongWO P.index)) :=
    Reduct.lift (Δ:={Param.statement (i+1)}) p (by
      intro q h
      rw [Set.mem_singleton_iff.mp h]
      exact uniform_tables i)
  exact (proves_iff _ _).mpr (Declared.accepts P (Reduct.same_program w))

theorem eps_lower (i : ℕ) :
    epsilonAbove (b (i+2)) ≤ programPTO (fun P => NoSearch P.index) i := by
  apply Power.lower (Dynamic.reaches (i+1))
  intro P n p
  have bd : BddAbove (selected (fun Q => NoSearch Q.index) i) := by
    refine ⟨pto i,?_⟩
    rintro _ ⟨Q,_,q,rfl⟩
    exact (Declared.full_le Q).trans (rank_le q)
  exact le_csSup bd ⟨P,n,push i P n p,rfl⟩

theorem strengthened (d : ℕ) (p : 0 < d) :
    b (d+1) < epsilonAbove (b (d+1)) ∧ epsilonAbove (b (d+1)) ≤ G d p ∧
    G d p ≤ mu (d+1) 7 ∧ mu (d+1) 7 < b (d+2) := by
  refine ⟨epsilonAbove_lt _,?_,FiniteBound.upper_dim d p⟩
  cases d with
  | zero => omega
  | succ k => exact (eps_lower k).trans (program_le _ _)

theorem one_gap :
    epsilonAbove (Ordinal.type OneY.Numeric.GeneratedLt) ≤ G 1 (by decide) ∧
    G 1 (by decide) ≤ mu 2 7 ∧ mu 2 7 < b 3 := by
  rw [← rank_calibration.2]
  exact (strengthened 1 (by decide)).2

#print axioms eps_lower
#print axioms strengthened
#print axioms one_gap
end OmegaY.PTO.Gap.Original
