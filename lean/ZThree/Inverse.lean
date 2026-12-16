import ZThree.Sealed

/-! The inverse of the hull collapse is represented by a genuine
graph in the working universe. Its behavior on membership,
canonical order and ordinal positions is exact on the small stage.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L S T : Space D} {P t p q x y : Obj D}
    {f j : Obj D → Obj D}

structure Lift (W : Scope D) (B : Space D) (t : Obj D) (f j : Obj D → Obj D) : Prop where
  graph : SetMap W (level B) j
  into : ∀ x, Inside B x → mem (j x) t
  cancel : ∀ x, Inside B x → f (j x)=x

theorem Condensed.inverse (C : Condensed W A B t f) :
    ∃ j, Lift W B t f j := by
  have u := Scope.lower_level C.upper
  have d : Link W (fun x y => mem y t ∧ f y=x) := fun x y => C.graph.link.link y x
  have v (x) (h : mem x (level B)) : ∃ y, mem y t ∧ (mem y t ∧ f y=x) := by
    obtain ⟨y,k,rfl⟩ := (C.range x).mp h
    exact ⟨y,k,k,rfl⟩
  obtain ⟨g,p,q,h⟩ := graph_of_link d u C.dom v
    (fun _ _ _ l _ k a b => (C.inject l k).mp (a.2.trans b.2.symm))
  obtain ⟨j,e,w,n⟩ := q.resolve p
  refine ⟨j,e,fun _ m => n _ ((mem_level _ _).mpr m),?_⟩
  intro x m
  exact ((h _ _).mp (w.read.mpr ⟨(mem_level _ _).mpr m,rfl⟩)).2.2.2

namespace Lift
variable (J : Lift W B t f j) (C : Condensed W A B t f)
include J C

theorem undo (m : mem x t) : j (f x)=x := by
  have p := C.iso.image _ ⟨m,C.inside m⟩
  exact (C.inject (J.into _ p) m).mp (J.cancel _ p)

theorem large (m : Inside B x) : Inside A (j x) := C.inside (J.into _ m)

theorem member (m : Inside B x) (n : Inside B y) : mem (j x) (j y) ↔ mem x y := by
  rw [←C.member (J.into _ m) (J.into _ n),J.cancel _ m,J.cancel _ n]

theorem order (m : Inside B x) (n : Inside B y) : before (j x) (j y) ↔ before x y := by
  rw [←C.order (J.into _ m) (J.into _ n),J.cancel _ m,J.cancel _ n]

omit C in
theorem inject (m : Inside B x) (n : Inside B y) : j x=j y ↔ x=y :=
  ⟨fun e => (J.cancel _ m).symm.trans ((congrArg f e).trans (J.cancel _ n)),congrArg _⟩

theorem ord_iff (m : Inside B x) : Ordinal (j x) ↔ Ordinal x := by
  constructor
  · intro u
    have l := C.ordinal (J.into _ m) u
    rwa [J.cancel _ m] at l
  intro u
  obtain ⟨y,t,e,rfl⟩ := (C.coneMap x).mp ((mem_ordinal _ _).mpr ⟨m,u⟩)
  rw [J.undo C t]
  exact member_ord (ordinal_ord _) e

theorem stage_image (h : S < B) (e : j (ordinal S)=ordinal T) :
    T < A := inside_ordinal.mp (e ▸ J.large C (inside_ordinal.mpr h))

theorem inside_target (h : S < B) (e : j (ordinal S)=ordinal T) (m : Inside B x) :
    Inside T (j x) ↔ Inside S x := by
  rw [←before_ordinal,←e,J.order C m (inside_ordinal.mpr h),before_ordinal]

end Lift

namespace AlignedHull
variable (C : AlignedHull W K A B L P t f q) (J : Lift W B t f j)
include C J

theorem critical : j (Obj.ordinal L)=Obj.ordinal K := by
  rw [←C.delta]
  exact J.undo C.toCondensed C.kappa

theorem includes (u : W.has (Obj.ordinal K)) (m : Inside L x) : j x=x := by
  obtain ⟨a,h⟩ := (C.below u _).mp m
  exact (congrArg j (C.fixed u a h)).symm.trans (J.undo C.toCondensed a)

theorem fixed_below (u : W.has (Obj.ordinal K)) (m : S < L) : j (Obj.ordinal S)=Obj.ordinal S :=
  C.includes J u (inside_ordinal.mpr m)

end AlignedHull
#print axioms Condensed.inverse
#print axioms AlignedHull.critical
#print axioms AlignedHull.includes
end GapStudy.ThreeSort.Local.Obj
