import ZThree.SendBirth

/-! Organize the ordinal part of a hull as an actual object. Under
the collapse its range is the upper ordinal determining the target
stage. The same identification works below each ordinal in the hull.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B S V : Space D} {t x y i j a : Obj D} {f : Obj D → Obj D}

def Ords (t a : Obj D) := ∀ x, mem x a ↔ mem x t ∧ Ordinal x

def Cone (t : Obj D) (f : Obj D → Obj D) (S V : Space D) :=
  ∀ y, mem y (ordinal V) ↔ ∃ x, mem x t ∧ mem x (ordinal S) ∧ f x=y

namespace Collapse
variable (C : Collapse W A t f)
include C

theorem cone (p : mem (Obj.ordinal S) t) (e : f (Obj.ordinal S) = Obj.ordinal V) :
    Cone t f S V := by
  intro y
  rw [←e]
  exact C.rule _ p _

theorem ordinals : ∃ a, W.has a ∧ Ords t a := ((Mark.id W).ordinal).sep C.dom

theorem ordinal_range (h : Ords t a) (p : RangeOf f a x) : Ordinal x := by
  constructor
  · intro y m z n
    obtain ⟨i,u,rfl⟩ := (p y).mp m
    obtain ⟨k,o⟩ := (h _).mp u
    obtain ⟨j,w,t,rfl⟩ := (C.rule _ k _).mp n
    exact (p _).mpr ⟨_,(h _).mpr ⟨w,member_ord o t⟩,rfl⟩
  intro y m
  obtain ⟨i,u,rfl⟩ := (p _).mp m
  obtain ⟨k,o⟩ := (h _).mp u
  exact (C.ordinal k o).1

theorem cone_of_range (h : Ords t a) (p : RangeOf f a (Obj.ordinal B)) :
    Cone t f A B := by
  intro y
  refine (p _).trans (exists_congr fun x => ?_)
  rw [h,mem_ordinal]
  exact ⟨fun ⟨⟨l,o⟩,m⟩ => ⟨l,⟨C.inside l,o⟩,m⟩,fun ⟨l,⟨_,o⟩,m⟩ => ⟨⟨l,o⟩,m⟩⟩

theorem height (u : W.has a) (h : Ords t a) :
    ∃ B, W.has (Obj.ordinal B) ∧ RangeOf f a (Obj.ordinal B) ∧ Cone t f A B := by
  have p : Sub a t := fun _ m => ((h _).mp m).1
  obtain ⟨x,v,e⟩ := (C.graph.sub u p).range u
  obtain ⟨B,rfl⟩ := all_ordinals (C.ordinal_range h e)
  exact ⟨B,v,e,C.cone_of_range h e⟩

theorem target_height (m : Covers W i t) (u : W.has i) :
    ∃ B, W.has (Obj.ordinal B) ∧ Covers W i (Obj.ordinal B) ∧ Cone t f A B := by
  obtain ⟨a,k,h⟩ := C.ordinals
  obtain ⟨B,v,p,q⟩ := C.height k h
  have l : Sub a t := fun _ m => ((h _).mp m).1
  exact ⟨B,v,(C.graph.sub k l).range_covered p u k v (m.sub l),q⟩

end Collapse

theorem Cone.image (p : Cone t f S V) (m : mem i t) (h : mem i (ordinal S)) :
    mem (f i) (ordinal V) := (p _).mpr ⟨_,m,h,rfl⟩

def Fiber (t : Obj D) (f : Obj D → Obj D) (i j : Obj D) :=
  (∀ x, mem x t → AtBirth i x → AtBirth j (f x)) ∧
  (∀ y, AtBirth j y → ∃ x, mem x t ∧ AtBirth i x ∧ f x=y) ∧
  ∀ x, mem x t → AtBirth i x → ∀ y, mem y t → AtBirth i y → (before (f x) (f y) ↔ before x y)

namespace Collapse
variable (C : Collapse W A t f)
include C

theorem at_fiber (h : StageIso t f S V) (k : mem (Obj.ordinal S) t)
    (e : f (Obj.ordinal S)=Obj.ordinal V) :
    Fiber t f (Obj.ordinal S) (Obj.ordinal V) := by
  unfold Fiber
  simp only [birth_iff]
  exact ⟨fun _ m q => C.new_image h k e m q,fun _ l => C.new_onto h k e l,
    fun _ m q _ n v => C.new_order h k e m n q v⟩

end Collapse
#print axioms Collapse.target_height
#print axioms Collapse.at_fiber
end GapStudy.ThreeSort.Local.Obj
