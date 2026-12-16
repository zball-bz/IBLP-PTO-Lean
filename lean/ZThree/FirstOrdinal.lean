import ZThree.OrderedBasis

/-!
The new ordinal is the first label of a stratum. The production
order therefore has as initial sections exactly the specified
stages at ordinal cuts.
-/
namespace GapStudy.ThreeSort.Local
open Function Space Program Production Ledger
variable {M : Model} {D : Basis M} [OrderedBasis D] {S : Space D}
    {x : Obj D} {a b : M.R}

namespace Obj

theorem query_rep (c : S.next.Label) (a b : M.R)
    (p : (run D.B D.ops S.old).has (label D.B D.B.zero a b))
    (e : EqualRow S.next.model (run D.B D.ops S.old) c.val (label D.B D.B.zero a b)) :
    place S.next c = ordinal S := by
  refine extensional fun z => ?_
  rw [mem_ordinal]
  constructor
  · intro m
    obtain ⟨j,rfl⟩ := Inside.down (S:=S.next) (y:=place S.next c) ⟨c,rfl⟩ m
    obtain ⟨u,v⟩ := (Program.entry p).mp ((e _).mp ((mem_at _ _).mp m))
    obtain ⟨k,l⟩ := old_onto u
    obtain rfl : move S.le_next k = j := Subtype.ext l
    rw [place_move]
    exact ⟨⟨k,rfl⟩,(ord_image _ _ k).mp ((fire_first (D:=D) _ _ _ _).mp v)⟩
  rintro ⟨⟨k,rfl⟩,o⟩
  rw [←place_move S.le_next k,mem_at]
  exact (e _).mpr ((Program.entry p).mpr ⟨old_image k,
    (fire_first (D:=D) _ _ _ _).mpr ((ord_image _ _ k).mpr o)⟩)

theorem first_label (S : Space D) :
    ∃ c : S.next.Label, place S.next c=ordinal S ∧
      ∀ u, S.next.model.lt u c.val ↔ S.old.has u := by
  let B := D.B
  let i := Height.tip B
  let R := run B D.ops S.old
  obtain ⟨a,b,p,t⟩ := first_request (prior_fixed _ _ _) S.old_good D.ops
  let q := label B B.zero a b
  have f : Fresh S.old R q := by
    refine ⟨p,?_,fun _ h l => (t _ h l).elim⟩
    intro u h v
    let c : S.next.Label := ⟨u,S.old_initial.has _ h⟩
    have g : EqualRow S.next.model R u q := fun z =>
      (S.old_initial.mem _ _ h).symm.trans (v z)
    obtain ⟨j,k⟩ := old_onto h
    have l : move S.le_next j=c := Subtype.ext k
    have e := query_rep c a b p g
    exact ordinal_out S ⟨j,by rw [←place_move S.le_next j,l,e]⟩
  have u := tag_pair f B i
  have v := S.next.valid.equation_row S.h.has_tip
  have g : (row B S.next.g i).has (B.pair i q) := by
    rw [v]
    exact ⟨_,u⟩
  let c : S.next.Label := ⟨_,i,S.h.has_tip,g⟩
  have e : EqualRow S.next.model R c.val q := by
    intro z
    refine ((Section.full _).belongs S.next.valid.sound S.h.has_tip g).trans ?_
    rw [v]
    exact tag_mem u
  refine ⟨c,query_rep _ a b p e,fun z => ?_⟩
  refine ((Section.full _).prior S.next.valid.sound S.h.has_tip g).trans ?_
  rw [v]
  exact (tag_order u).trans
    ⟨fun h => h.resolve_right (fun ⟨_,j,l⟩ => t _ j.2.1 l),Or.inl⟩

theorem before_ordinal (S : Space D) (x : Obj D) :
    before x (ordinal S) ↔ Inside S x := by
  obtain ⟨c,e,p⟩ := first_label S
  rw [←e]
  constructor
  · intro m
    obtain ⟨j,rfl⟩ := Inside.before (S:=S.next) (y:=place S.next c) ⟨c,rfl⟩ m
    obtain ⟨k,l⟩ := old_onto ((p _).mp ((before_at _ _).mp m))
    obtain rfl : move S.le_next k = j := Subtype.ext l
    exact ⟨_,(place_move _ _).symm⟩
  rintro ⟨j,rfl⟩
  rw [←place_move S.le_next j,before_at]
  exact (p _).mpr (old_image j)

theorem level_order (S : Space D) (x : Obj D) :
    mem x (level S) ↔ before x (ordinal S) :=
  (mem_level S x).trans (before_ordinal _ _).symm

end Obj
#print axioms Obj.before_ordinal
#print axioms Obj.level_order
end GapStudy.ThreeSort.Local
