import ZThree.FiberTest

/-!
Condensation for the finite generating hierarchy, with arbitrary
additional closure demands. The resulting elementary facts are
exactly those required by the given demands. No global satisfaction
class or external well-order assumption is used.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B S V : Space D} {μ a t : Obj D} {f : Obj D → Obj D}
    {P : Obj D → Prop}

theorem Collapse.isomorphisms (C : Collapse W A t f) (p : W.has (Obj.ordinal B))
    (e : Cone t f A B) :
    StageIso t f A B ∧ ∀ S V, mem (Obj.ordinal S) t → f (Obj.ordinal S)=Obj.ordinal V →
      StageIso t f S V := by
  have q := C.fibers p e
  exact ⟨C.from_fibers e (fun _ m h => q _ m (member_ord (ordinal_ord _) h)),
    fun _ _ m h => C.from_fibers (C.cone m h)
      (fun _ n k => q _ n (member_ord (ordinal_ord _) k))⟩

structure Condensed (W : Scope D) (A B : Space D) (t : Obj D) (f : Obj D → Obj D)
    : Prop extends Collapse W A t f where
  upper : W.has (Obj.ordinal B)
  coneMap : Cone t f A B
  iso : StageIso t f A B
  levels : ∀ S V, mem (Obj.ordinal S) t → f (Obj.ordinal S)=Obj.ordinal V → StageIso t f S V

theorem Condensed.range (C : Condensed W A B t f) : RangeOf f t (level B) := by
  intro z
  rw [mem_level]
  constructor
  · intro h
    obtain ⟨x,p,e⟩ := C.iso.onto _ h
    exact ⟨_,p.1,e⟩
  rintro ⟨x,h,rfl⟩
  exact C.iso.image x ⟨h,C.inside h⟩

theorem Condensed.order (C : Condensed W A B t f) {x y : Obj D}
    (u : mem x t) (v : mem y t) : before (f x) (f y) ↔ before x y :=
  C.iso.earlier _ _ ⟨u,C.inside u⟩ ⟨v,C.inside v⟩

theorem condense (s : Setting W (level A) μ)
    (u : W.has a) (m : Sub a (level A)) (p : Covers W μ a) (d : Demand W (level A) μ P) :
    ∃ B t f, Condensed W A B t f ∧ Sub a t ∧ Covers W μ t ∧
      Covers W μ (ordinal B) ∧ Covers W μ (level B) ∧ P t := by
  obtain ⟨t,f,C,h,k,q⟩ := hull_collapse s u m p d
  obtain ⟨B,v,l,e⟩ := C.target_height k s.basis.coding.1
  obtain ⟨g,r⟩ := C.isomorphisms v e
  have c : Condensed W A B t f := ⟨C,v,e,g,r⟩
  exact ⟨B,t,f,c,h,k,l,C.graph.range_covered c.range s.basis.coding.1 C.dom
    (Scope.lower_level v) k,q⟩

theorem condense_fixed (s : Setting W (level A) μ)
    (u : W.has a) (m : Sub a (level A)) (p : Covers W μ a) (k : Trans a) :
    ∃ B : Space D, W.has (ordinal B) ∧ Covers W μ (ordinal B) ∧ Sub a (level B) := by
  obtain ⟨B,t,f,C,h,_,l,_,_⟩ := condense s u m p (Demand.trivial s)
  refine ⟨B,C.upper,l,?_⟩
  intro x v
  exact (C.range x).mpr ⟨_,h _ v,C.rule.fixes C.graph u k h _ v⟩

#print axioms condense
#print axioms condense_fixed
end GapStudy.ThreeSort.Local.Obj
