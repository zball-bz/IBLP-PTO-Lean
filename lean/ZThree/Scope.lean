import ZThree.Window

/-! The whole class and each nonempty limit segment support the
same finite operations. We use the full ambient objects for the
carrier, with an explicit predicate for the selected segment. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} {S T : Space D}
    {x y z : Obj D}

inductive Scope (D : Basis M)
  | all
  | atLimit (S : Space D) (h : Limit S)

namespace Scope
variable {U : Scope D}
def has : Scope D → Obj D → Prop
  | .all, _ => True
  | .atLimit S _, x => Inside S x

theorem lower (h : U.has y) (p : before x y) : U.has x := by
  cases U with
  | all => trivial
  | atLimit S _ => exact Inside.before h p

theorem down (h : U.has y) (p : mem x y) : U.has x := lower h (earlier p)

def full (S : Space D) (U : Scope D) := ∀ x, Inside S x → U.has x

theorem lower_stage [Adequate D] (p : U.has x) :
    ∃ S, U.has (level S) ∧ Inside S x := by
  cases U with
  | all =>
    obtain ⟨S,a,rfl⟩ := rep x
    exact ⟨S,trivial,a,rfl⟩
  | atLimit S h =>
    obtain ⟨T,t,u⟩ := earlier_stage h p
    exact ⟨_,level_lower t,u⟩

variable [Adequate D]
theorem dbl (h : U.has x) (k : U.has y) : U.has (Obj.dbl x y) := by
  cases U with
  | all => trivial
  | atLimit S p => exact in_double p h k

theorem pair (h : U.has x) (k : U.has y) : U.has (Obj.pair x y) := by
  cases U with
  | all => trivial
  | atLimit S p => exact in_pair p h k

theorem union (h : U.has x) : U.has (Obj.union x) := by
  cases U with
  | all => trivial
  | atLimit S p => exact in_union p h

theorem product (h : U.has x) (k : U.has y) : U.has (Obj.product x y) := by
  cases U with
  | all => trivial
  | atLimit S p => exact in_product p h k

theorem minus (h : U.has x) (k : U.has y) : U.has (Obj.minus x y) := by
  cases U with
  | all => trivial
  | atLimit S p => exact in_minus p h k

theorem domain (h : U.has x) : U.has (Obj.domain x) := by
  cases U with
  | all => trivial
  | atLimit S p => exact in_domain p h

theorem adj (h : U.has x) (k : U.has y) : U.has (Obj.adj x y) := union (dbl h (dbl k k))

theorem lower_level (p : U.has (ordinal S)) : U.has (level S) := by
  cases U with
  | all => trivial
  | atLimit T _ => exact level_lower (inside_ordinal.mp p)

theorem ordinal_of_level (p : U.has (level S)) : U.has (ordinal S) := by
  cases U with
  | all => trivial
  | atLimit T _ =>
    exact inside_ordinal.mpr (Space.lt_iff.mpr fun h => level_out _ (Inside.up p h))

theorem exists_object (U : Scope D) : ∃ x, U.has x := by
  cases U with
  | all =>
    obtain ⟨x⟩ := occupied D
    exact ⟨x,trivial⟩
  | atLimit S h =>
    obtain ⟨i,a⟩ := h.1
    exact ⟨_,level_lower (at_lt a)⟩

end Scope
#print axioms Scope.lower_stage
end GapStudy.ThreeSort.Local.Obj
