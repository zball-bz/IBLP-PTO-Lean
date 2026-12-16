import ZThree.Cones

/-! Agreement on the strictly earlier strata implies an isomorphism
at a cut. This treats successor and limit cuts alike. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B S V : Space D} {t x y i j a : Obj D} {f : Obj D → Obj D}

theorem AtBirth.less (p : AtBirth i x) (q : AtBirth j y) (h : mem i j) : before x y := by
  obtain ⟨S,rfl⟩ := all_ordinals p.1
  obtain ⟨T,rfl⟩ := all_ordinals q.1
  exact born_earlier ((birth_iff _ _).mp p) ((birth_iff _ _).mp q) (ordinal_lt.mp h)

namespace Collapse
variable (C : Collapse W A t f)
include C

theorem mark (u : HereAt t S x) :
    ∃ i, mem i t ∧ mem i (Obj.ordinal S) ∧ AtBirth i x := by
  obtain ⟨i,p⟩ := birth_ordinal x
  exact ⟨i,C.model.born _ u.1 _ p,(p.member (ordinal_ord S)).mp
    ((before_ordinal _ _).mpr u.2),p⟩

theorem from_fibers (e : Cone t f S V)
    (d : ∀ i, mem i t → mem i (Obj.ordinal S) → Fiber t f i (f i)) :
    StageIso t f S V := by
  constructor
  · intro x u
    obtain ⟨i,p,m,h⟩ := C.mark u
    have q := (d _ p m).1 _ u.1 h
    exact (before_ordinal _ _).mp ((q.member (ordinal_ord V)).mpr (e.image p m))
  · intro y u
    obtain ⟨j,l⟩ := birth_ordinal y
    have m := (l.member (ordinal_ord V)).mp ((before_ordinal _ _).mpr u)
    obtain ⟨i,p,k,rfl⟩ := (e _).mp m
    obtain ⟨x,n,h,rfl⟩ := (d _ p k).2.1 _ l
    exact ⟨_,⟨n,(before_ordinal _ _).mp ((h.member (ordinal_ord S)).mpr k)⟩,rfl⟩
  intro x y u v
  obtain ⟨i,p,m,h⟩ := C.mark u
  obtain ⟨j,q,k,g⟩ := C.mark v
  have h' := (d _ p m).1 _ u.1 h
  have g' := (d _ q k).1 _ v.1 g
  rcases comparable h.1 g.1 with l|rfl|l
  · exact iff_of_true (h'.less g' ((C.member p q).mpr l)) (h.less g l)
  · exact (d _ p m).2.2 _ u.1 h _ v.1 g
  have b := g'.less h' ((C.member q p).mpr l)
  exact iff_of_false (fun r => irrefl _ (trans r b))
    (fun r => irrefl _ (trans r (g.less h l)))

theorem inductive_fiber (m : mem i t) (o : Ordinal i)
    (h : ∀ j, mem j t → mem j i → Fiber t f j (f j)) :
    Fiber t f i (f i) := by
  obtain ⟨S,rfl⟩ := all_ordinals o
  obtain ⟨V,u⟩ := all_ordinals (C.ordinal m (ordinal_ord _))
  have p := C.from_fibers (C.cone m u.symm) h
  rw [←u]
  exact C.at_fiber p m u.symm

end Collapse
#print axioms Collapse.inductive_fiber
end GapStudy.ThreeSort.Local.Obj
