import ZThree.DoubleChain

/-! Double-definition comprehension is WO-conservative over the
preceding positive universal level in the chosen three-sort calculus.
The declared relation and the domain program are kept verbatim.
No iBLP comparison or arithmetic-truth oracle is used here. -/
namespace GapStudy.ThreeSort.Double
open Arithmetic Local Tagged OmegaY.PTO.Gap GapStudy.Fragments

theorem retract (j : ℕ) {q : Declared.Order}
    (h : derives (theory (j+2)) q) : derives (T (j+1)) q := by
  obtain ⟨l,t⟩ := finite_layers h
  apply (level_WO _ _).mpr
  intro M m a
  obtain ⟨B⟩ := Inner.lift_old m a
  obtain ⟨D,u,_,W,K,k⟩ := prepared_arithmetic B a
  obtain ⟨A⟩ := chooseFrame k
  obtain ⟨S,b⟩ := A.satisfies k l
  exact A.wo_back k.schemas (t _ A.numeric S b)

theorem same_wo (j : ℕ) (q : Declared.Order) :
    derives (theory (j+2)) q ↔ derives (T (j+1)) q :=
  ⟨retract j,extends_level (j+1)⟩

theorem same_primitive (j : ℕ) (p : Primitive.Presented) :
    proven Primitive.reading (theory (j+2)) p ↔ proven Primitive.reading (T (j+1)) p :=
  same_wo j p.declared

theorem same_size (j : ℕ) :
    size Primitive.reading (theory (j+2))=size Primitive.reading (T (j+1)) ∧
    size convention (theory (j+2))=size convention (T (j+1)) := by
  constructor
  · refine le_antisymm (Fragments.upper _ ?_) (Fragments.upper _ ?_)
    · exact fun p h => instance_le _ ((same_primitive j p).mp h)
    exact fun p h => instance_le _ ((same_primitive j p).mpr h)
  refine le_antisymm (Fragments.upper _ ?_) (Fragments.upper _ ?_)
  · exact fun q h => instance_le _ ((same_wo j q).mp h)
  exact fun q h => instance_le _ ((same_wo j q).mpr h)

#print axioms retract
#print axioms same_wo
#print axioms same_primitive
#print axioms same_size
end GapStudy.ThreeSort.Double
