import ZThree.DoubleConservative
import ZThree.Equality

/-! Exact positive-level double-definition equalities. The formula
parameter j is external. There is no additional choosing scheme. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments IBLP IBLP.Shift

theorem delta2_ca (j : ℕ) :
    size Primitive.reading (Double.theory (j+2))=R (op D (j+2)) ∧
    size convention (Double.theory (j+2))=R (op D (j+2)) :=
  ⟨(Double.same_size j).1.trans (pi2_ca j).1,(Double.same_size j).2.trans (pi2_ca j).2⟩

theorem delta2_ca_order (j : ℕ) :
    size Primitive.reading (Double.theory (j+2)) =
      @Ordinal.type _ (priorTo (op D (j+2))) (order_below (IBLP.Shift.TR.seed_path j)) :=
  (delta2_ca j).1.trans (strict_rank (IBLP.Shift.TR.seed_path j)).symm

theorem delta2_ca_spectrum (j : ℕ) : RealizedAt (Double.theory (j+2)) (op D (j+2)) := by
  intro α
  obtain ⟨a,b⟩ := pi2_ca_spectrum j α
  exact ⟨(exists_congr fun p => and_congr (Double.same_primitive j p) Iff.rfl).trans a,
    (exists_congr fun q => and_congr (Double.same_wo j q) Iff.rfl).trans b⟩

#print axioms delta2_ca
#print axioms delta2_ca_order
#print axioms delta2_ca_spectrum
end GapStudy.Joint
