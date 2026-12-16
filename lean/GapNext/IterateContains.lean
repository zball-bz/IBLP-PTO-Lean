import GapNext.IterateInduction

/-! Every finite descending sequence in a proved presentation has a visible copy, keeping the domain program and its witnesses separate. -/
namespace GapStudy.GapNext.Iterate.Spec
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
open Ceiling
open Ceiling.Universal (hit hit_pr S length entry entry_pr digit value_digit edge)
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}

noncomputable section
variable (T : Spec)

open Universal (Dom prior decr)
variable (Q : Declared.Order)
def stores (k : ℕ) (t : ℕ → Dom Q) (z : ℕ) :=
  T.valid z ∧ length z=k ∧ ∀ i, i<k → entry z i=Nat.pair (Numeric.request Q) (t i).val

theorem traces (p : Thin.Bare.proves T.theory Q) (t : ℕ → Dom Q) (h : decr Q k t) :
    ∃ f : ℕ → ℕ, ∀ i, i+1<k → T.trace (Numeric.request Q) (t (i+1)).val (t i).val (f i) := by
  have w (i : ℕ) : ∃ b, i+1<k → T.trace (Numeric.request Q) (t (i+1)).val (t i).val b := by
    by_cases l : i+1<k
    · have r : Numeric.Edge Raw.standardModel (Numeric.request Q) (t (i+1)).val (t i).val := by
        rw [Numeric.std_edge]
        exact ⟨(t _).property,(t _).property,h _ l⟩
      obtain ⟨b,v⟩ := T.trace_exists (T.certified Q p) r
      exact ⟨b,fun _ => v⟩
    exact ⟨0,fun e => (l e).elim⟩
  exact Classical.axiomOfChoice w

theorem contains (p : Thin.Bare.proves T.theory Q) (t : ℕ → Dom Q) (h : decr Q k t) :
    ∃ z, T.stores Q k t z := by
  obtain ⟨b,v⟩ := T.traces Q p t h
  obtain ⟨z,l,g,w⟩ := Universal.encode k (fun i => Nat.pair (Numeric.request Q) (t i).val) b
  refine ⟨z,?_,l,g⟩
  intro i a e
  rw [l] at a e
  rw [l,w _ a,g 0 (by omega),g _ e,g _ a,Nat.unpair_pair,Nat.unpair_pair,Nat.unpair_pair]
  exact v _ e

theorem extend {t : ℕ → Dom Q} (a : T.stores Q k t x) {s : ℕ → Dom Q}
    (b : T.stores Q (k+1) s y) (p : ∀ i, i<k → s i=t i) : T.order S y x := by
  refine .inr ⟨(T.recognizes _).mpr b.1,(T.recognizes _).mpr a.1,.inr ⟨?_,.inl ?_⟩⟩
  · intro i l
    change i<length x at l
    rw [a.2.1] at l
    exact (b.2.2 _ (by omega)).trans (by rw [p _ l];exact (a.2.2 _ l).symm)
  exact a.2.1.trans_lt ((Nat.lt_succ_self _).trans_eq b.2.1.symm)

#print axioms contains
end
end GapStudy.GapNext.Iterate.Spec
