import Bridge.Restrict
import Bridge.Limit
import Bridge.Dimensions

/-! Exact ordinal of the external union of the positive height axioms.
Keep the same syntax, inference rules and WO programs throughout.
A finite proof uses only one window size, and all its consequences
persist in every sufficiently high original thin theory. -/
namespace GapStudy
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Thin.Bare

namespace Window
variable {φ : Formula} {d e : ℕ}

/-- The positive orders start at dimension 1. -/
def unionTheory := ⋃ i : ℕ, single (i+1)

theorem support : ded unionTheory φ ↔ ∃ i : ℕ, ded (single (i+1)) φ :=
  directed_proof (F:=fun i => single (i+1)) (fun h _ p => weaker (Nat.succ_le_succ h) p)

theorem reflection (p : ded (stage d) φ) : ded (single (d+1)) φ := by
  apply p.cut
  rintro _ (b|⟨k,h,r,rfl⟩)
  · exact .hyp (.inl b)
  exact weaker (by omega) (read k r)

theorem sandwich :
    (ded core φ → ded unionTheory φ) ∧ (ded unionTheory φ → ded eventual φ) := by
  constructor
  · intro p
    obtain ⟨d,q⟩ := core_support.mp p
    exact support.mpr ⟨d,reflection q⟩
  intro p
  obtain ⟨d,q⟩ := support.mp p
  exact eventual_proof.mpr ⟨d,fun i l => high_window (Nat.succ_le_succ l) q⟩

theorem fixed_upper (d : ℕ) : pto (single (d+1)) ≤ Original.pto d :=
  pto_le fun Q p => Original.rank_le (A:=Q) (high_window le_rfl p)

theorem fixed_lower (k : ℕ) : b (k+1) ≤ pto (single (k+2)) :=
  (finite_bounds k).1.trans (pto_le fun Q p => otp_le (Q:=Q) (reflection p))

theorem advancing (d : ℕ) :
    pto (single (d+1)) < pto (single (d+5)) := by
  have l : b (d+3) < b (d+4) :=
    (epsilonAbove_lt _).trans (seed_jump (d+3) (by omega))
  exact ((fixed_upper d).trans (Original.upper d)).trans_lt (l.trans_le (fixed_lower (d+3)))

theorem exact_union : pto unionTheory = omegaType := by
  have l : pto core ≤ pto unionTheory := pto_le fun Q p => otp_le (Q:=Q) (sandwich.1 p)
  have u : pto unionTheory ≤ pto eventual := pto_le fun Q p => otp_le (Q:=Q) (sandwich.2 p)
  exact le_antisymm (u.trans_eq GapStudy.comparison.2.1) (core_low.trans l)

theorem cofinal :
    (⨆ i : ℕ, pto (single (i+1))) = omegaType := by
  rw [←exact_union]
  apply le_antisymm
  · exact ciSup_le fun i => pto_le fun Q h => otp_le (Q:=Q) (support.mpr ⟨i,h⟩)
  refine pto_le fun Q h => ?_
  obtain ⟨d,p⟩ := support.mp h
  exact (otp_le (Q:=Q) p).trans (le_ciSup Ordinal.bddAbove_of_small d)

theorem same_full_program {P : Presentation}
    (h : Proven strongBase OmegaY.PTO.unionTheory P) :
    proves unionTheory (Declared.ofFull P) ∧
    ∃ d, ∀ i, d ≤ i → Original.proves i (Declared.ofFull P) :=
  ⟨sandwich.1 (same_program h),
    (eventual_programs _).mp (eventually_core (same_program h))⟩

theorem every_program {Q : Declared.Order} (h : proves unionTheory Q) :
    Q.otp < omegaType ∧ ∃ d, ∀ i, d ≤ i → Original.proves i Q :=
  ⟨bounded_eventual (Q:=Q) (sandwich.2 h),(eventual_programs _).mp (sandwich.2 h)⟩
end Window

def falsum : Formula := .neg (.eq 0 0)

/-- A single contradiction would bound the whole strict supremum by
one of its terms. The argument uses no external model of set theory. -/
theorem dimension_consistent (i : ℕ) : ¬ ded (theory true i) falsum := by
  intro e
  have all (Q : Declared.Order) : Original.proves i Q := by
    apply OneY.PairPTO.ACA.Second.complete
    intro U ne V D a b h
    obtain ⟨x⟩ := ne
    obtain ⟨X,m⟩ := a
    exact (sound e b h (fun _ => x) (fun _ => X) (fun _ => m) rfl).elim
  apply (Original.strict_upper i).not_ge
  rw [← Original.sup_eq_omega]
  apply ciSup_le
  intro j
  change pto (theory true j) ≤ Original.pto i
  exact pto_le fun Q _ => Original.rank_le (all Q)

theorem consistent :
    ¬ded eventual falsum ∧ ¬ded Window.unionTheory falsum ∧ ¬ded core falsum := by
  have h : ¬ ded eventual falsum := by
    intro d
    obtain ⟨i,e⟩ := eventual_proof.mp d
    exact dimension_consistent i (e i le_rfl)
  exact ⟨h,fun d => h (Window.sandwich.2 d),fun d => h (eventually_core d)⟩

theorem three_limits :
    (∀ φ, ded (⋃ i : ℕ, theory true i) φ) ∧ ¬ded eventual falsum ∧
    pto core = omegaType ∧ pto Window.unionTheory = omegaType ∧
    pto eventual = omegaType ∧ (⨆ i : ℕ, Original.pto i) = omegaType :=
  ⟨inconsistent_union,consistent.1,comparison.1,Window.exact_union,comparison.2.1,Original.sup_eq_omega⟩

#print axioms Window.support
#print axioms Window.sandwich
#print axioms Window.fixed_upper
#print axioms Window.fixed_lower
#print axioms Window.advancing
#print axioms Window.exact_union
#print axioms Window.cofinal
#print axioms Window.same_full_program
#print axioms Window.every_program
#print axioms dimension_consistent
#print axioms consistent
#print axioms three_limits
end GapStudy
