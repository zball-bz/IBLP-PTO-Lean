import ZThree.Descent

/-!
Parameters for a stage alphabet. The constructible alphabet gives
one instance for free. Making just these fields explicit permits
another pass over a larger internally well-ordered collection
of reals without changing the underlying arithmetic structure.
-/
namespace GapStudy.ThreeSort.Local
variable {M : Model}

structure Alphabet (M : Model) extends Ground M where
  C : M.R → Prop
  earlier : M.R → M.R → Prop
  selection : Selection M C earlier
  c_def : Unary (M:=M) C
  c_num : ∀ i, C (toGround.numeral i)
  c_pair : ∀ {x y}, C x → C y → C (toGround.pair x y)

instance : Coe (Alphabet M) (Ground M) := ⟨Alphabet.toGround⟩

def standard (B : Ground M) : Alphabet M :=
  ⟨B,B.C,B.earlier,B.selection,B.c_def,B.c_num,B.c_pair⟩

namespace Alphabet
variable (B : Alphabet M)
theorem ord_def : Binary (M:=M) B.earlier := B.selection.test
theorem total {x y} (p : B.C x) (q : B.C y) :
    B.earlier x y ∨ x=y ∨ B.earlier y x := B.selection.total p q

theorem criterion {P : M.R → Prop} {E : M.R → M.R → Prop}
    (p : Unary (M:=M) P) (e : Binary (M:=M) E) (sub : ∀ x, P x → B.C x) :
    (∀ q, ¬ Stream B.toGround P E q) ↔ InternalWF M P E :=
  no_stream_iff B.toGround B.selection p e sub

def Least (P : M.R → Prop) (x : M.R) :=
  B.C x ∧ P x ∧ ∀ y, B.C y → B.earlier y x → ¬P y

theorem select {P : M.R → Prop} (p : Simple (realCtx M) P)
    (e : ∃ x, B.C x ∧ P x) : ∃! x, B.Least P x := by
  obtain ⟨F,h⟩ := p.realizeR B.low
  obtain ⟨x,c,l⟩ := e
  obtain ⟨y,d,t,m⟩ := B.selection.wf F ⟨_,c,(h _).mpr l⟩
  refine ⟨y,⟨d,(h _).mp t,fun z g u r => m z g u ((h z).mpr r)⟩,?_⟩
  rintro z ⟨g,w,k⟩
  rcases B.total g d with a|a|a
  · exact (m z g a ((h _).mpr w)).elim
  · exact a
  exact (k y d a ((h _).mp t)).elim

end Alphabet
#print axioms standard
#print axioms Alphabet.criterion
end GapStudy.ThreeSort.Local
