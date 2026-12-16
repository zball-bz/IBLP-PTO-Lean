import ZThree.BoundedLogic

/-! Cofinality, finite closure, and common bounds in a limit segment.
The word 'limit' below includes a nonemptiness condition. -/
namespace GapStudy.ThreeSort.Local
open Function
variable {M : Model} {D : Basis M} {S T U : Space D}
    {x y z : Obj D} {i j : M.R}

namespace Space
def Limit (S : Space D) := (∃ i, S.h.has i) ∧ ∀ i, S.h.has i → ∃ j, S.h.has j ∧ S.h.lt i j

theorem Limit.between (h : Limit S) (p : T < S) : ∃ U, T < U ∧ U < S := by
  obtain ⟨i,a,e⟩ := Height.lt_iff_cut.mp p
  obtain ⟨j,b,l⟩ := h.2 i a
  exact ⟨_,e.1.lt_trans (Height.cut_mono a b l),at_lt b⟩

theorem Limit.next (h : Limit S) (p : T < S) : T.next < S := by
  obtain ⟨_,u,v⟩ := h.between p
  exact Height.Le.lt_trans (next_le.mpr u) v

theorem Limit.common (h : T < S) (p : U < S) :
    ∃ V, V < S ∧ T ≤ V ∧ U ≤ V := by
  rcases Space.le_total T U with q|q
  · exact ⟨_,p,q,Space.le_refl _⟩
  exact ⟨_,h,Space.le_refl _,q⟩

theorem counts_limit (D : Basis M) : Limit (counts D) := by
  refine ⟨⟨_,counts_num _ D.B.zero⟩,?_⟩
  intro i p
  obtain ⟨n,rfl⟩ := (counts_has _ _).mp p
  exact ⟨_,counts_num _ (D.B.succ n),(counts_lt _ _ _).mpr (D.B.ar.lt_succ _)⟩

end Space

namespace Obj
open Space
theorem earlier_stage (s : Limit S) (h : Inside S x) : ∃ T, T < S ∧ Inside T x := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨i,t⟩ := birth a
  obtain ⟨j,p,q⟩ := s.2 _ t.1
  exact ⟨_,at_lt p,(born_before t p).mpr q⟩

theorem common_stage (s : Limit S) (h : Inside S x) (k : Inside S y) :
    ∃ T, T < S ∧ Inside T x ∧ Inside T y := by
  obtain ⟨_,l,a⟩ := earlier_stage s h
  obtain ⟨_,m,b⟩ := earlier_stage s k
  obtain ⟨U,t,u,v⟩ := Limit.common l m
  exact ⟨U,t,a.up u,b.up v⟩

variable [Adequate D]

theorem in_double (s : Limit S) (h : Inside S x) (k : Inside S y) :
    Inside S (dbl x y) := by
  obtain ⟨T,t,u,v⟩ := common_stage s h k
  exact (u.dbl_next v).up (next_le.mpr t)

theorem in_pair (s : Limit S) (h : Inside S x) (k : Inside S y) :
    Inside S (pair x y) :=
  in_double s (in_double s h h) (in_double s h k)

theorem in_product (s : Limit S) (h : Inside S x) (k : Inside S y) :
    Inside S (product x y) := by
  obtain ⟨T,t,u,v⟩ := common_stage s h k
  exact (u.product_next v).up (next_le.mpr (s.next (s.next t)))

theorem in_union (s : Limit S) (h : Inside S x) : Inside S (union x) := by
  obtain ⟨T,t,v⟩ := earlier_stage s h
  exact v.union_next.up (next_le.mpr t)

theorem in_minus (s : Limit S) (h : Inside S x) (k : Inside S y) : Inside S (minus x y) := by
  obtain ⟨T,t,u,v⟩ := common_stage s h k
  obtain ⟨z,q,f⟩ := form_minus u v
  have e : z=minus x y := extensional fun _ => (f _).trans (mem_minus _ _ _).symm
  exact e ▸ q.up (next_le.mpr t)

theorem in_domain (s : Limit S) (h : Inside S x) : Inside S (domain x) := by
  obtain ⟨T,t,v⟩ := earlier_stage s h
  obtain ⟨z,q,f⟩ := form_domain v
  have e : z=domain x := extensional fun _ => (f _).trans (mem_domain _ _).symm
  exact e ▸ q.up (next_le.mpr t)

theorem in_adj (s : Limit S) (h : Inside S x) (k : Inside S y) : Inside S (adj x y) :=
  in_union s (in_double s h (in_double s k k))

theorem level_lower (h : T < S) : Inside S (level T) := (level_in T).up (next_le.mpr h)

theorem level_bounded (s : Limit S) (h : Inside S x) :
    ∃ a, Inside S a ∧ ∀ z, before z x → mem z a := by
  obtain ⟨T,t,p⟩ := earlier_stage s h
  exact ⟨level T,level_lower t,fun _ w => (mem_level _ _).mpr (p.before w)⟩

end Obj
#print axioms Obj.earlier_stage
#print axioms Obj.in_product
end GapStudy.ThreeSort.Local
