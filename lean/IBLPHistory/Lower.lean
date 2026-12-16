import IBLPHistory.Guard
import ZThree.LowArithmetic

/-! Termination inside an arbitrary elementary number model suffices
for the real lower-bound proof obligation. No computation is presumed
to preserve the original index when arithmetic truth is removed. -/
namespace GapStudy.History
open IBLP IBLP.WF030 IBLP.Shift ThreeSort ThreeSort.Arithmetic
open OmegaY.PTO.Gap
open GapStudy.Fragments
variable {X : Diagram} {r j : ℕ}

def Semantic (r : ℕ) (X : Diagram) :=
  ∀ M : ThreeSort.Model, Numeric M → LevelCA M r → TrueArithmetic M →
    ∀ a : SetTree.Arithmetic M.pred (Arithmetic.Reals M), Terminates M a.raw X

def Reads (r : ℕ) (X : Diagram) := ∀ u, Semantic r (op X u)

theorem witness_above (s : Sound X) (t : Semantic r X) :
    ∃ Q : Primitive.Presented, proven Primitive.reading (Tagged.T r) Q ∧
      IBLP.Shift.R X < Q.otp := by
  have h := discharge (r:=r) (A:=Forest.full X s) (Forest.effective s)
  obtain ⟨Q,p,g⟩ := h (by
    intro M m a u
    obtain ⟨b⟩ := Inner.lift_old m a
    exact internal_run s b u (t M m a u b))
  exact ⟨Q,p,(Forest.dominates s).trans g⟩

theorem per_child (s : Sound X) (t : Reads r X) :
    Fragments.A Primitive.reading (Tagged.T r) X :=
  fun u => witness_above (s.next u) (t u)

theorem at_point (t : Reads (j+1) (point j)) :
    IBLP.Shift.R (point j) ≤ Fragments.size Primitive.reading (Tagged.T (j+1)) :=
  lower _ (sound030.next (j+2)) (per_child (sound030.next (j+2)) t)

theorem exact_if (t : Reads (j+1) (point j))
    (u : Fragments.B Primitive.reading (Tagged.T (j+1)) (point j)) :
    Fragments.size Primitive.reading (Tagged.T (j+1)) = IBLP.Shift.R (point j) :=
  Primitive.calibrated j (per_child (sound030.next _) t) u

theorem total_lower (t : ∀ j, ∃ k, Reads (k+1) (point j)) :
    IBLP.Shift.R D ≤ Fragments.size Primitive.reading Tagged.Z := by
  rw [levels_cofinal,Primitive.fragments]
  apply ciSup_le
  intro j
  obtain ⟨k,h⟩ := t j
  have v := sound030.next (j+2)
  exact (lower _ v (per_child v h)).trans (le_ciSup Ordinal.bddAbove_of_small k)

theorem total_if (t : ∀ j, ∃ k, Reads (k+1) (point j))
    (b : ∀ k Q, proven Primitive.reading (Tagged.T (k+1)) Q → ∃ i, Q.otp ≤ IBLP.Shift.R (point i)) :
    Fragments.size Primitive.reading Tagged.Z = IBLP.Shift.R D :=
  Fragments.total _ (Tagged.tower _ _ _ _) (fun j =>
    let ⟨k,h⟩ := t j
    ⟨k,per_child (sound030.next _) h⟩) b

#print axioms witness_above
#print axioms per_child
#print axioms at_point
#print axioms exact_if
#print axioms total_lower
#print axioms total_if
end GapStudy.History
