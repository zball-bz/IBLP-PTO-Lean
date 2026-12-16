import ZThree.WeakOrder

/-!
An uncountable ordinal in some interpreted universe over the
*same* Henkin structure.

If the reals of the first interpretation are externally enumerable
by a low graph, the missing-type argument excludes an ordinal from
the first interpretation's countably enumerated ordinals. Otherwise
we use these reals themselves as the new well-ordered alphabet.
The complete alphabet is a height, and a supposed enumeration in
the second interpretation would yield just such an external graph.
Neither case needs a condensation hypothesis.
-/
namespace GapStudy.ThreeSort.Local
open Space
variable {M : Model} {B : Alphabet M} {D : Basis M}

namespace Obj
variable [Adequate D]

def Large (S : Space D) := ¬Covers .all (omegaObj D) (ordinal S)

theorem first_large (p : Sized M (domainReal D)) :
    ∃ S : Space D, Large S := by
  obtain ⟨H,l⟩ := Height.exclude D.B D.t p
  refine ⟨ofHeight D H,?_⟩
  rintro ⟨g,_,h⟩
  obtain ⟨a,t,u⟩ := survey h
  exact l a t _ u

theorem second_large (p : ¬Sized M (domainReal D)) :
    ∃ S : Space (ordered (second D) D.t), Large S := by
  let A := second D
  obtain ⟨H,t,_⟩ := Height.make (B:=A) A.c_def A.ord_def (fun _ h => h)
    (alphabet_order D) A.selection.wf
  refine ⟨ofHeight (ordered A D.t) H,?_⟩
  intro h
  obtain ⟨R,v⟩ := small_height h
  have e : H.has = domainReal D := funext fun _ => propext (t _)
  apply p
  rw [←e]
  exact ⟨R,v⟩

end Obj

theorem uncountable (B : Ground M) (t : LevelCA M 1) :
    ∃ D : Basis M, ∃ _ : OrderedBasis D, D.B.toGround=B ∧
      ∃ S : Space D, Obj.Large S := by
  let D := ordered (standard B) t
  by_cases p : Sized M (Obj.domainReal D)
  · exact ⟨D,inferInstance,rfl,Obj.first_large p⟩
  exact ⟨ordered (Obj.second D) t,inferInstance,rfl,Obj.second_large p⟩

theorem uncountable_model (m : Arithmetic.Numeric M) (t : LevelCA M 1) :
    ∃ D : Basis M, ∃ _ : OrderedBasis D, ∃ S : Space D, Obj.Large S := by
  obtain ⟨B⟩ := ground m t
  obtain ⟨D,h,_,u⟩ := uncountable B t
  exact ⟨D,h,u⟩

#print axioms uncountable
#print axioms uncountable_model
end GapStudy.ThreeSort.Local
