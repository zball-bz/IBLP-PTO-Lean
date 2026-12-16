import ZThree.CutProof
import Recode.Equivalence

/-! The entire spectrum is an initial segment of the ordinals.
Here existence of a program is essential. Provability is never
inferred from the external type of an arbitrarily given program. -/
namespace GapStudy.ThreeSort.Arithmetic.Primitive
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap GapStudy.Fragments
variable {Γ : Set Formula} {q : Presented} {α : Ordinal.{0}}

theorem cut_proven (z : Tagged.T 0 ⊆ Γ) (h : proven reading Γ q) (i : ℕ) :
    proven reading Γ (q.cut i) := by
  change Derives (calculus base woAll) Γ (wo (q.cut i).declared)
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b t
  obtain ⟨a,_⟩ := (Tagged.T_models (d:=0) ne).mp (fun _ r => t _ (z r))
  have m := (base_iff a ne).mp b
  have v : Valid W D (wo q.declared) := sound
    (show Derives (calculus base woAll) Γ (wo q.declared) from h) b t
  exact (lift_valid a ne _).mpr ((WO_iff m _).mpr (q.cut_WO i m
    ((WO_iff m q.declared).mp ((lift_valid a ne _).mp v))))

theorem cut_exact (z : Tagged.T 0 ⊆ Γ) (h : proven reading Γ q) (l : α<q.otp) :
    ∃ i, proven reading Γ (q.cut i) ∧ (q.cut i).otp=α := by
  letI := q.well
  obtain ⟨x,e⟩ := Ordinal.typein_surj _ l
  exact ⟨x.val,cut_proven z h _,(q.cut_type x).trans e⟩

theorem full_spectrum (z : Tagged.T 0 ⊆ Γ) :
    (∃ p : Presented, proven reading Γ p ∧ p.otp=α) ↔ α < size reading Γ := by
  constructor
  · rintro ⟨q,h,rfl⟩
    rw [Recode.equivalent z]
    exact q.same_type.symm.trans_lt (Recode.separate (q:=q.declared) z h)
  intro l
  have y : ∃ q : Presented, proven reading Γ q ∧ α<q.otp := by
    by_contra e
    exact l.not_ge (Fragments.upper _ fun q h => le_of_not_gt fun d => e ⟨q,h,d⟩)
  obtain ⟨q,h,k⟩ := y
  obtain ⟨i,d,e⟩ := cut_exact z h k
  exact ⟨q.cut i,d,e⟩

theorem recursive_spectrum (z : Tagged.T 0 ⊆ Γ) :
    (∃ q : Declared.Order, derives Γ q ∧ q.otp=α) ↔ α < size convention Γ := by
  constructor
  · rintro ⟨q,h,rfl⟩
    exact Recode.separate z h
  intro h
  rw [←Recode.equivalent z] at h
  obtain ⟨q,t,e⟩ := (full_spectrum z).mpr h
  exact ⟨q.declared,t,q.same_type.trans e⟩

#print axioms cut_proven
#print axioms cut_exact
#print axioms full_spectrum
#print axioms recursive_spectrum
end GapStudy.ThreeSort.Arithmetic.Primitive
