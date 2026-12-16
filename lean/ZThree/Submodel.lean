import ZThree.FirstRequest

/-! A hull preserves membership, distinguishes different objects,
keeps birth ordinals and retains the finite construction menu.
Additional operations and witness requirements may be imposed.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A : Space D} {μ a t : Obj D} {f : Obj D → Obj D} {P : Obj D → Prop}

structure Submodel (A : Space D) (t : Obj D) : Prop where
  sub : Sub t (level A)
  ext : ExtensionalOn t mem
  born : Retains t
  early : HasEarlier (level A) t
  know : Knows (level A) t

theorem level_trans (A : Space D) : Trans (level A) :=
  fun _ h _ m => (mem_level _ _).mpr (((mem_level _ _).mp h).down m)

theorem submodel_demand (s : Setting W (level A) μ) :
    Demand W (level A) μ (Submodel A) := by
  have e := extensional_demand s (level_trans A)
  have q := (retain_demand s).and s ((earlier_demand s).and s (knows s))
  exact (e.and s q).weaken fun _ _ v d => ⟨v,d.1,d.2.1,d.2.2.1,d.2.2.2⟩

structure Collapse (W : Scope D) (A : Space D) (t : Obj D) (f : Obj D → Obj D) : Prop where
  model : Submodel A t
  dom : W.has t
  graph : SetMap W t f
  rule : Collapses t mem f

theorem hull_collapse (s : Setting W (level A) μ)
    (u : W.has a) (m : Sub a (level A)) (p : Covers W μ a) (d : Demand W (level A) μ P) :
    ∃ t f, Collapse W A t f ∧ Sub a t ∧ Covers W μ t ∧ P t := by
  obtain ⟨t,h,l,_,k,b,w⟩ := ((submodel_demand s).and s d).realize s u m p
  obtain ⟨f,v,q⟩ := collapse s.schemas h
    (R:=mem) (fun _ _ _ _ x y => Plain.mem x y) (well_mem h)
  exact ⟨t,f,⟨b,h,v,q⟩,l,k,w⟩

namespace Collapse
variable (C : Collapse W A t f) {x y : Obj D} {S : Space D}
include C

theorem inside (m : mem x t) : Inside A x := (mem_level _ _).mp (C.model.sub _ m)

theorem inject (p : mem x t) (q : mem y t) : f x=f y ↔ x=y :=
  ⟨C.rule.injective C.graph C.dom (well_mem C.dom) C.model.ext p q,fun e => congrArg _ e⟩

theorem member (p : mem x t) (q : mem y t) : mem (f x) (f y) ↔ mem x y :=
  C.rule.reflects C.graph C.dom (well_mem C.dom) C.model.ext p q

theorem birth (p : mem x t) (h : NewAt S x) : mem (ordinal S) t := C.model.born _ p _ h.birth

theorem old_nonempty (p : mem (ordinal S) t) (u : ∃ x, Inside S x) :
    ∃ x, mem x t ∧ Inside S x := by
  obtain ⟨x,m⟩ := u
  have q := (before_ordinal _ _).mpr m
  obtain ⟨z,h,e⟩ := C.model.early _ p ⟨x,(mem_level _ _).mpr ((C.inside p).before q),q⟩
  exact ⟨z,h,(before_ordinal _ _).mp e⟩

theorem ordinal (p : mem x t) (h : Ordinal x) : Ordinal (f x) := by
  have tr (x : Obj D) (u : mem x t) (v : Trans x) : Trans (f x) := by
    intro y m z n
    obtain ⟨j,q,w,rfl⟩ := (C.rule x u _).mp m
    obtain ⟨i,k,l,rfl⟩ := (C.rule j q _).mp n
    exact C.rule.image k u (v _ w _ l)
  refine ⟨tr _ p h.1,?_⟩
  intro y m
  obtain ⟨j,q,w,rfl⟩ := (C.rule _ p _).mp m
  exact tr _ q (h.2 _ w)

end Collapse
#print axioms hull_collapse
#print axioms Collapse.member
end GapStudy.ThreeSort.Local.Obj
