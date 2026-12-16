import GapNext.UniversalInduction

/-! Witness data go after the visible digits. They can change when a new element is appended without disturbing the earlier visible string or its lexicographic comparisons. -/
namespace GapStudy.GapNext.Ceiling.Universal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}


noncomputable section
variable (Q : Declared.Order)
abbrev Dom := {x // Descent.inside standard Q.dom x}
abbrev prior (x y : Dom Q) := standard Q.rel x.val y.val

def decr (k : ℕ) (t : ℕ → Dom Q) := ∀ i, i+1<k → prior Q (t (i+1)) (t i)
def stores (k : ℕ) (t : ℕ → Dom Q) (z : ℕ) :=
  valid z ∧ length z=k ∧ ∀ i, i<k → entry z i=Nat.pair (Numeric.request Q) (t i).val

theorem encode (k : ℕ) (a b : ℕ → ℕ) :
    ∃ z, length z=k ∧ (∀ i, i<k → entry z i=a i) ∧ ∀ i, i<k → entry z (k+i)=b i := by
  let f (i : ℕ) := if i<k then a i else b (i-k)
  obtain ⟨c,v⟩ := S.M.collect (f:=f) trivial (k+k)
  let z := S.pair k c
  have r {i} (h : i<k+k) : entry z i=f i := by
    rw [entry,Raw.digit,show S.right z=c from S.right_pair _ _,S.get]
    exact v _ h
  refine ⟨z,S.left_pair _ _,fun i l => (r (by omega)).trans (if_pos l),?_⟩
  intro i l
  rw [r (by omega)]
  unfold f
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

theorem traces (p : ThreeSort.Arithmetic.derives Weak.W Q) (t : ℕ → Dom Q) (h : decr Q k t) :
    ∃ f : ℕ → ℕ, ∀ i, i+1<k → trace (Numeric.request Q) (t (i+1)).val (t i).val (f i) := by
  have w (i : ℕ) : ∃ b, i+1<k → trace (Numeric.request Q) (t (i+1)).val (t i).val b := by
    by_cases l : i+1<k
    · have r : Numeric.Edge Raw.standardModel (Numeric.request Q) (t (i+1)).val (t i).val := by
        rw [Numeric.std_edge]
        exact ⟨(t _).property,(t _).property,h _ l⟩
      obtain ⟨b,v⟩ := trace_exists (Checker.certified Q p) r
      exact ⟨b,fun _ => v⟩
    exact ⟨0,fun e => (l e).elim⟩
  exact Classical.axiomOfChoice w

theorem contains (p : ThreeSort.Arithmetic.derives Weak.W Q) (t : ℕ → Dom Q) (h : decr Q k t) :
    ∃ z, stores Q k t z := by
  obtain ⟨b,v⟩ := traces Q p t h
  obtain ⟨z,l,g,w⟩ := encode k (fun i => Nat.pair (Numeric.request Q) (t i).val) b
  refine ⟨z,?_,l,g⟩
  intro i a e
  rw [l] at a e
  rw [l,w _ a,g 0 (by omega),g _ e,g _ a,Nat.unpair_pair,Nat.unpair_pair,Nat.unpair_pair]
  exact v _ e

theorem extend {t : ℕ → Dom Q} (a : stores Q k t x) {s : ℕ → Dom Q}
    (b : stores Q (k+1) s y) (p : ∀ i, i<k → s i=t i) : order S y x := by
  refine .inr ⟨(recognizes _).mpr b.1,(recognizes _).mpr a.1,.inr ⟨?_,.inl ?_⟩⟩
  · intro i l
    change i<length x at l
    rw [a.2.1] at l
    exact (b.2.2 _ (by omega)).trans (by rw [p _ l];exact (a.2.2 _ l).symm)
  exact a.2.1.trans_lt ((Nat.lt_succ_self _).trans_eq b.2.1.symm)

#print axioms contains
end
end GapStudy.GapNext.Ceiling.Universal
