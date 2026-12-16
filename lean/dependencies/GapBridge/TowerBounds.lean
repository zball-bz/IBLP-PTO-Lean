import GapBridge.TowerLift
import GapBridge.Full

/-! Every fixed finite iterate of next-epsilon is strictly below the
WO ordinal of the corresponding thin theory, even for the spectrum
of primitive recursive programs. -/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open Thin Reduct

def extraTheory (i : ℕ) : Set Formula := {Param.statement (i+1), Gap.Tower.iterate}

theorem all_lifts (i n : ℕ) :
    Power.Reach (extraTheory i) (Order.succ (epsilonAbove^[n] (b (i+2)))) := by
  apply Gap.Tower.finite (by simp [extraTheory])
  obtain ⟨P,h,g,d,v⟩ := Dynamic.reaches (i+1)
  exact ⟨P,h,g,Derives.mono d (Set.singleton_subset_iff.mpr (by simp [extraTheory])),v⟩

theorem beyond (i n : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ proves i (Declared.ofFull P) ∧
      epsilonAbove^[n] (b (i+2)) < P.otp := by
  obtain ⟨P,_,ns,pr,h⟩ := all_lifts i n
  obtain ⟨Q,s,d,e⟩ := strong_cofinal ns pr
  have w : Derives outer (Defined.axioms true i) (tr (strongWO Q.index)) :=
    Reduct.lift (Δ:=extraTheory i) d (by
      intro q k
      rcases Set.mem_insert_iff.mp k with c|c
      · rw [c];exact uniform_tables i
      rw [Set.mem_singleton_iff.mp c]
      exact iterate_predicates i)
  exact ⟨Q,s,(proves_iff _ _).mpr (Declared.accepts Q (Reduct.same_program w)),
    (Order.succ_le_iff.mp h).trans_le e⟩

theorem strict_iterates (i n : ℕ) :
    epsilonAbove^[n] (b (i+2)) < programPTO (fun P => NoSearch P.index) i := by
  obtain ⟨P,h,p,l⟩ := beyond i n
  have bd : BddAbove (selected (fun Q => NoSearch Q.index) i) := by
    refine ⟨pto i,?_⟩
    rintro _ ⟨Q,_,q,rfl⟩
    exact (Declared.full_le Q).trans (rank_le q)
  exact l.trans_le (le_csSup bd ⟨P,h,p,rfl⟩)

noncomputable def nextLimit (a : Ordinal.{0}) := ⨆ n : ℕ, epsilonAbove^[n] a

theorem epsilon_interval (d : ℕ) (p : 0<d) :
    epsilonAbove (b (d+1)) < nextLimit (b (d+1)) ∧
    nextLimit (b (d+1)) ≤ G d p ∧ G d p ≤ mu (d+1) 7 ∧ mu (d+1) 7 < b (d+2) := by
  refine ⟨?_,?_,FiniteBound.upper_dim d p⟩
  · exact Ordinal.lt_iSup_iff.mpr ⟨2,epsilonAbove_lt _⟩
  cases d with
  | zero => omega
  | succ i =>
    apply Ordinal.iSup_le_iff.mpr
    exact fun n => (strict_iterates i n).le.trans (program_le _ i)

theorem arithmetic_strict (d : ℕ) (p : 0<d) :
    woPTO aca₀ {Dynamic.allBands d} < G d p := by
  rw [(Dynamic.full_exact d).1]
  exact (epsilon_interval d p).1.trans_le (epsilon_interval d p).2.1

theorem one_tower :
    nextLimit (Ordinal.type OneY.Numeric.GeneratedLt) ≤ G 1 (by decide) ∧
      G 1 (by decide) ≤ mu 2 7 ∧ mu 2 7 < b 3 := by
  rw [← rank_calibration.2]
  exact (epsilon_interval 1 (by decide)).2

#print axioms beyond
#print axioms strict_iterates
#print axioms epsilon_interval
#print axioms arithmetic_strict
#print axioms one_tower
end OmegaY.PTO.Gap.Original
