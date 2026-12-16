import ZThree.Limit

/-! Restricted closure at a limit segment, including the operation
symbols used for the evaluation of bounded formulas. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [Adequate D] {S : Space D}
    {x y : Obj D} {R : Obj D → Obj D → Prop}

theorem local_id (s : Limit S) (a : Inside S x) :
    ∃ u, Inside S u ∧ ∀ w, mem w u ↔ ∃ i, mem i x ∧ w=pair i i := by
  obtain ⟨T,l,h⟩ := earlier_stage s a
  obtain ⟨u,t,q⟩ := form_id h
  exact ⟨u,t.up (next_le.mpr (s.next (s.next l))),q⟩

theorem local_proj (s : Limit S) (v : Bool) (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S u ∧
      ∀ z, mem z u ↔ ∃ i j, mem i x ∧ mem j y ∧ z=pair (pair i j) (coord v i j) := by
  obtain ⟨T,l,h,k⟩ := common_stage s a b
  obtain ⟨u,t,q⟩ := form_projection v h k
  exact ⟨u,t.up (next_le.mpr (s.next (s.next (s.next (s.next l))))),q⟩

theorem local_comp (s : Limit S) (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S u ∧
      ∀ z, mem z u ↔ ∃ i j k, mem (pair i j) x ∧ mem (pair j k) y ∧ z=pair i k := by
  obtain ⟨T,l,h,k⟩ := common_stage s a b
  obtain ⟨u,t,q⟩ := form_comp h k
  exact ⟨u,t.up (next_le.mpr (s.next (s.next l))),q⟩

theorem local_test (s : Limit S) (a : Inside S x) (b : Inside S y) (p : Atom D R) :
    ∃ u, Inside S u ∧
      ∀ z, mem z u ↔ ∃ i j, mem (pair z i) x ∧ mem (pair z j) y ∧ R i j := by
  obtain ⟨T,l,h,k⟩ := common_stage s a b
  obtain ⟨u,t,q⟩ := form_test h k p
  exact ⟨u,t.up (next_le.mpr l),q⟩

#print axioms local_proj
end GapStudy.ThreeSort.Local.Obj
