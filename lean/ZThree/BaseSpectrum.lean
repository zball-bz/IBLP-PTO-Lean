import ZThree.BaseModel

/-!
# Same-code conservativity at family level zero

The second-order base is the arithmetic signature of WO-PTO-Lean,
with every standard comprehension instance and set induction. The
same argument gives transfer of arbitrary second-order sentences.
-/
namespace GapStudy.ThreeSort.Inner
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap
open GapStudy.ThreeSort.Arithmetic
open Formula GapStudy.Fragments

def Z2 : Set Formula :=
  {p | ∃ q x X, ¬ q.free true X ∧ p = comprehension x X q}

theorem z2_models {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} :
    (∀ p ∈ Z2, Valid W D p) ↔ SetTree.Full W D := by
  constructor
  · exact fun a p x X h => a _ ⟨p,x,X,h,rfl⟩
  rintro a _ ⟨q,x,X,h,rfl⟩
  exact a q x X h

theorem zero_conservation (p : Formula) :
    Derives (calculus base woAll) (Tagged.T 0) (liftFormula p) ↔
      Derives aca₀ Z2 p := by
  rw [liftFormula,level_iff]
  constructor
  · intro h
    apply OneY.PairPTO.ACA.Second.complete
    intro N _ W D ne b z
    obtain ⟨A⟩ := SetTree.arithmetic (show ModelOf paBase W D from ⟨ne,b⟩) (z2_models.mp z)
    have v := (low_iff (expand A) p).mp (h _ (expanded_base A) (expanded_zero A))
    rw [same_reals] at v
    exact v
  intro d M b t
  have f := lower_full (both_outputs.mp t).1
  exact (low_iff M p).mpr (sound d b.base (z2_models.mpr f))

def wo₂ (q : Declared.Order) := Descent.declaredWO q.dom q.rel
def wo₂PR (q : Primitive.Presented) := wo₂ q.declared

noncomputable def rec₂ : Convention Formula Declared.Order := ⟨aca₀,wo₂,Declared.Order.otp⟩
noncomputable def prim₂ : Convention Formula Primitive.Presented :=
  ⟨aca₀,wo₂PR,Primitive.Presented.otp⟩

theorem rec_program (q : Declared.Order) :
    proven convention (Tagged.T 0) q ↔ proven rec₂ Z2 q := zero_conservation _

theorem prim_program (q : Primitive.Presented) :
    proven Primitive.reading (Tagged.T 0) q ↔ proven prim₂ Z2 q := zero_conservation _

theorem zero_ordinals :
    size convention (Tagged.T 0) = size rec₂ Z2 ∧
    size Primitive.reading (Tagged.T 0) = size prim₂ Z2 := by
  constructor
  · apply le_antisymm
    · exact GapStudy.Fragments.upper _ fun _ p => instance_le _ ((rec_program _).mp p)
    exact GapStudy.Fragments.upper _ fun _ p => instance_le _ ((rec_program _).mpr p)
  apply le_antisymm
  · exact GapStudy.Fragments.upper _ fun _ p => instance_le _ ((prim_program _).mp p)
  exact GapStudy.Fragments.upper _ fun _ p => instance_le _ ((prim_program _).mpr p)

#print axioms zero_conservation
#print axioms rec_program
#print axioms prim_program
#print axioms zero_ordinals
end GapStudy.ThreeSort.Inner
