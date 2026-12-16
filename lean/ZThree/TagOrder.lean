import ZThree.ParametersMin

/-! Actual request tags at the final stage of a successor history.
The relative order on the new objects is exactly the request order.
These facts also characterize the earliest request by its extension.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Program Production Ledger
variable {M : Model} {D : Basis M} {S : Space D}
    {x y z : Obj D} {p q r : M.R}

noncomputable section
def options (S : Space D) := run D.B D.ops S.old
def topTag (S : Space D) (a p : M.R) :=
  Tag D.B S.old (options S) (Height.tip D.B) a p

def Tagged (S : Space D) (x : Obj D) (p : M.R) :=
  ∃ a : S.next.Label, place S.next a=x ∧ topTag S a.val p

theorem Tagged.fresh (h : Tagged S x p) : Fresh S.old (options S) p := by
  obtain ⟨_,_,u⟩ := h
  exact u.2

theorem NewAt.tagged (h : NewAt S x) : ∃ p, Tagged S x p := by
  obtain ⟨⟨a,rfl⟩,w⟩ := h
  obtain ⟨p,t⟩ := new_tag (a:=a) w
  exact ⟨p,a,rfl,t⟩

theorem tag_included {a : M.R} (h : topTag S a p) :
    (row D.B S.next.g (Height.tip D.B)).has a := by
  rw [S.next.valid.equation_row S.h.has_tip]
  exact ⟨_,h⟩

theorem tag_absent {a : M.R} (h : topTag S a p) : ¬ S.old.has a :=
  fun g => (S.next.valid.sound _ S.h.has_tip).away _ g (tag_included h)

theorem Tagged.entries (h : Tagged S x p) :
    ∀ z, mem z x ↔ ∃ j : S.Label, place S j=z ∧ (options S).mem (move S.le_next j).val p := by
  obtain ⟨a,rfl,e⟩ := h
  have q (u) : S.next.model.mem u a.val ↔ (options S).mem u p := by
    refine ((Section.full _).belongs S.next.valid.sound S.h.has_tip (tag_included e)).trans ?_
    rw [S.next.valid.equation_row S.h.has_tip]
    exact tag_mem e
  intro z
  constructor
  · intro w
    obtain ⟨j,rfl⟩ := Inside.down (S:=S.next) (y:=place S.next a) ⟨a,rfl⟩ w
    have t := (q _).mp ((mem_at _ _).mp w)
    obtain ⟨k,d⟩ := old_onto t.1
    obtain rfl : move S.le_next k=j := Subtype.ext d
    exact ⟨_,(place_move _ _).symm,t⟩
  rintro ⟨j,rfl,u⟩
  rw [←place_move S.le_next j,mem_at]
  exact (q _).mpr u

theorem Tagged.compare (h : Tagged S x p) (k : Tagged S y q) :
    before x y ↔ (options S).lt p q := by
  obtain ⟨a,rfl,g⟩ := h
  obtain ⟨b,rfl,t⟩ := k
  rw [before_at]
  refine ((Section.full _).prior S.next.valid.sound S.h.has_tip (tag_included t)).trans ?_
  rw [S.next.valid.equation_row S.h.has_tip]
  refine tag_order_of_new g t ?_
  rintro z h ⟨_,p⟩
  exact tag_absent p h

theorem Tagged.read (h : Tagged S x p) (j : S.Label) :
    mem (place S j) x ↔ (options S).mem (move S.le_next j).val p := by
  rw [h.entries]
  refine ⟨?_,fun u => ⟨_,rfl,u⟩⟩
  rintro ⟨k,w,u⟩
  obtain rfl := place_injective _ w
  exact u

theorem Tagged.first (h : Tagged S x p) (m : (options S).has q)
    (u : ∀ j : S.Label, mem (place S j) x ↔ (options S).mem (move S.le_next j).val q) :
    ¬(options S).lt q p := by
  intro l
  apply h.fresh.2.2 q m l
  intro z
  by_cases t : S.old.has z
  · obtain ⟨j,rfl⟩ := old_onto t
    exact (u j).symm.trans (h.read _)
  exact iff_of_false (fun k => t k.1) (fun k => t k.1)

end
#print axioms Tagged.compare
#print axioms Tagged.first
end GapStudy.ThreeSort.Local.Obj
