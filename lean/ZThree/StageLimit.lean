import ZThree.CodedStage

/-!
A limit stage is the union of its set of earlier stages. Their
canonical predecessor descriptions are bounded, so the membership
and image graphs can be formed in the same scope.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {a b : X → Obj D}
    {x y z : Obj D}

def PredSet (x y : Obj D) := ∀ z, mem z y ↔ before z x

omit [Adequate D] in
theorem PredSet.unique (p : PredSet x y) (q : PredSet x z) : y=z :=
  extensional fun _ => (p _).trans (q _).symm

theorem pred_test (p : Mark W τ a) (q : Mark W τ b) :
    Fast W τ (fun w => PredSet (a w) (b w)) := by
  have t : Fast W τ (fun w => ∀ z, mem z (b w) → before z (a w)) := by
    refine allMember q ?_
    intro Y υ π m z k
    exact k.before (m.mark p)
  have u : Fast W τ (fun w => ∀ z, before z (a w) → mem z (b w)) := by
    refine allEarlier p ?_
    intro Y υ π m z k
    exact k.mem (m.mark q)
  exact (t.and u).congr fun _ =>
    ⟨fun ⟨s,v⟩ z => ⟨s z,v z⟩,fun f => ⟨fun _ => (f _).mp,fun _ => (f _).mpr⟩⟩

theorem pred_plain (p : Mark W τ a) (q : Mark W τ b) :
    Plain W τ (fun w => PredSet (a w) (b w)) :=
  fun {_} e {_ _ _} m => pred_test (m.pull (p.widen e)) (m.pull (q.widen e))

theorem pred_exists (p : W.has x) : ∃ y, W.has y ∧ PredSet x y :=
  Scope.part_set (c:=true) p

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {S T : Space D} {r : ℕ} {μ : Obj D}

theorem earlier_levels (v : W.has (ordinal S)) :
    ∃ c, W.has c ∧ ∀ x, mem x c ↔ ∃ T, T < S ∧ level T=x := by
  let P := fun x => ∃ i, mem i (ordinal S) ∧ PredSet i x
  have d : Predicate W P := by
    intro X τ x h
    refine exMember (Mark.const v) ?_
    intro Y υ π m i t
    exact pred_test t (m.mark h)
  obtain ⟨c,t,k⟩ := d.sep (Scope.lower_level v)
  refine ⟨c,t,fun x => (k _).trans ?_⟩
  constructor
  · rintro ⟨_,i,h,p⟩
    obtain ⟨T,rfl⟩ := all_ordinals (member_ord (ordinal_ord S) h)
    exact ⟨_,ordinal_lt.mp h,PredSet.unique (level_order T) p⟩
  rintro ⟨T,h,rfl⟩
  exact ⟨(mem_level _ _).mpr (level_lower h),_,ordinal_lt.mpr h,level_order _⟩

theorem limit_cover (s : Schemas W (r+1)) (p : Pairable W μ)
    (l : Limit S) (u : W.has (ordinal S)) (c : Covers W μ (ordinal S))
    (k : ∀ T, T < S → Covers W μ (level T)) : Covers W μ (level S) := by
  obtain ⟨b,v,d⟩ := earlier_levels u
  have q : Covers W μ b := by
    refine CoveredOfImage (R:=PredSet) pred_test p.1 u v c ?_
      (fun _ _ _ _ _ _ h w => h.unique w)
    intro y h
    obtain ⟨T,a,rfl⟩ := (d _).mp h
    exact ⟨_,ordinal_lt.mpr a,level_order _⟩
  have w : Covers W μ (union b) := by
    refine union_cover s p v q ?_
    intro y h
    obtain ⟨T,a,rfl⟩ := (d _).mp h
    exact k _ a
  refine w.sub ?_
  intro x t
  obtain ⟨T,a,e⟩ := earlier_stage l ((mem_level _ _).mp t)
  exact (mem_union _ _).mpr ⟨_,(d _).mpr ⟨_,a,rfl⟩,(mem_level _ _).mpr e⟩

#print axioms limit_cover
end GapStudy.ThreeSort.Local.Obj
