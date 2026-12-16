import ReplayBlock.Returns
import Recode.Equivalence
import IBLPHistory.Lower

/-! Proof-by-proof strict bounds at the actual unshifted levels.
No hypotheses about a model construction or fragment comparison
enter the upper bounds. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments Station History
open IBLP IBLP.Shift IBLP.WF030

theorem finite_bound (j : ℕ) :
    Fragments.B Primitive.reading (Tagged.T (j+1)) (point j) :=
  Seed.upper_if (Position.restore j) (Position.retreat j)

theorem finite_recursive (j : ℕ) :
    Fragments.B convention (Tagged.T (j+1)) (point j) := by
  intro q h
  obtain ⟨p,u,l⟩ := Recode.strict (Γ:=Tagged.T (j+1)) (q:=q) (Tagged.mono (Nat.zero_le _)) h
  exact l.trans (finite_bound _ p u)

theorem finite_size (j : ℕ) :
    size Primitive.reading (Tagged.T (j+1)) ≤ R (point j) ∧
    size convention (Tagged.T (j+1)) ≤ R (point j) :=
  ⟨Fragments.upper _ fun q e => (finite_bound j q e).le,
   Fragments.upper _ fun q e => (finite_recursive j q e).le⟩

theorem full_size :
    size Primitive.reading Tagged.Z ≤ R D ∧ size convention Tagged.Z ≤ R D := by
  rw [Primitive.fragments,full_sup,levels_cofinal]
  exact ⟨ciSup_mono Ordinal.bddAbove_of_small (fun j => (finite_size j).1),
    ciSup_mono Ordinal.bddAbove_of_small (fun j => (finite_size j).2)⟩

theorem full_bound : Fragments.B convention Tagged.Z D := by
  intro q h
  exact (Recode.separate (Γ:=Tagged.Z) (q:=q) (Tagged.included _) h).trans_le full_size.2

theorem full_primitive : Fragments.B Primitive.reading Tagged.Z D := by
  intro q h
  exact q.same_type.symm.trans_lt (full_bound q.declared h)

theorem fragment_from_reading {j : ℕ} (l : Reads (j+1) (point j)) :
    size Primitive.reading (Tagged.T (j+1)) = R (point j) ∧
    size convention (Tagged.T (j+1)) = R (point j) :=
  Primitive.mixed j (per_child (sound030.next _) l) (finite_recursive j)

theorem total_from_reading (l : ∀ j, ∃ k, Reads (k+1) (point j)) :
    size Primitive.reading Tagged.Z = R D ∧ size convention Tagged.Z = R D := by
  have d := le_antisymm full_size.1 (total_lower l)
  exact ⟨d,Recode.total.symm.trans d⟩

#print axioms finite_bound
#print axioms finite_recursive
#print axioms finite_size
#print axioms full_size
#print axioms full_bound
#print axioms full_primitive
#print axioms fragment_from_reading
#print axioms total_from_reading
end GapStudy.Joint
