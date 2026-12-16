import ZThree.Positions

/-! The downwards image of the fixed positions of the hull is a
represented subset of the small target ordinal. All of its points
pass the eligibility check for a low position.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L : Space D} {P p q t x i : Obj D} {f : Obj D → Obj D}

namespace AlignedHull
variable (C : AlignedHull W K A B L P t f q)
include C

theorem fixed {x : Obj D} (h : W.has (Obj.ordinal K)) (a : mem x t) (m : Inside K x) :
    f x=x := C.full.fix h C.toCondensed a m

theorem below (h : W.has (Obj.ordinal K)) (x : Obj D) :
    Inside L x ↔ mem x t ∧ Inside K x :=
  fixed_segment h C.full C.toCondensed C.kappa C.delta

theorem image_ordinal (a : mem x t) : Ordinal (f x) ↔ Ordinal x := by
  refine ⟨fun h => ?_,C.ordinal a⟩
  have v := C.iso.image _ ⟨a,C.inside a⟩
  have w := (mem_ordinal _ _).mpr ⟨v,h⟩
  obtain ⟨y,m,k,e⟩ := (C.coneMap _).mp w
  exact (C.inject m a).mp e ▸ member_ord (ordinal_ord _) k

theorem mapped_inside (a : mem x t) (h : Ordinal (f x)) :
    mem (f x) (Obj.ordinal B) := (mem_ordinal _ _).mpr ⟨C.iso.image _ ⟨a,C.inside a⟩,h⟩

theorem mapped_small (a : mem x t) (h : Ordinal (f x)) :
    mem (f x) (Obj.ordinal K) :=
  (ordinal_ord _).1 _ (ordinal_lt.mpr C.smallB) _ (C.mapped_inside a h)

theorem outside_delta (a : mem x t) (n : ¬mem x (Obj.ordinal K)) :
    ¬mem (f x) (Obj.ordinal L) := by
  rw [←C.delta,C.member a C.kappa]
  exact n

theorem maps_limit (a : mem x t) (v : LimitOrdinal x) (n : mem (omegaObj D) x)
    (h : W.has (Obj.ordinal K)) : Admits (f x) := by
  have o : Ordinal (f x) := C.ordinal a v.1
  have m := (C.member C.omega a).mpr n
  have l := C.fixed h C.omega (inside_ordinal.mpr (Height.Lt.trans C.highL
    (Height.Lt.trans C.ltB C.smallB)))
  rw [l] at m
  refine ⟨⟨o,⟨_,m⟩,?_⟩,m⟩
  intro i b
  obtain ⟨y,w,d,rfl⟩ := (C.rule _ a _).mp b
  obtain ⟨S,rfl⟩ := all_ordinals v.1
  have r := C.next y w
  exact ⟨_,(C.member r a).mpr (next_below ((limit_iff _).mp v) d),
    (C.member w r).mpr (self_adj _)⟩

theorem allowed_image (d : Forcing W K P) (a : mem x t) (v : FixedPos W K x) :
    Admits (f x) :=
  C.maps_limit a (v.allowed d.data.toWorking).1 (v.allowed d.data.toWorking).2 d.data.first.1

theorem shadow (d : Forcing W K P) :
    ∃ b, W.has b ∧ ∀ x, mem x t → Ordinal (f x) →
      (mem (f x) b ↔ FixedPos W K x) := by
  obtain ⟨c,v,k⟩ := d.fixed_set C.dom
  obtain ⟨g,h,l⟩ := C.graph
  have r : Predicate W (fun y => ∃ x, mem x c ∧ At g x y) := by
    intro X τ y u
    refine exMember (Mark.const v) ?_
    intro Y υ π m x t
    exact (Mark.const h).entry t (m.mark u)
  obtain ⟨b,u,e⟩ := r.sep C.upper
  refine ⟨b,u,?_⟩
  intro x a o
  refine (e _).trans ⟨?_,fun w => ⟨C.mapped_inside a o,x,(k _).mpr ⟨a,w⟩,(l _ _).mpr ⟨a,rfl⟩⟩⟩
  rintro ⟨_,y,m,t⟩
  obtain ⟨q,v⟩ := (k _).mp m
  exact (C.inject q a).mp ((l _ _).mp t).2 ▸ v

end AlignedHull
#print axioms AlignedHull.maps_limit
#print axioms AlignedHull.shadow
end GapStudy.ThreeSort.Local.Obj
