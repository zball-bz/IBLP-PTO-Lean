import ZThree.PassBounds

/-! The observable part of a pending map. Once a column can be
reached from the closed source, the value and the entire initial
graph agree in every extension. Range truncation keeps the
designated incoming composite exactly, including its domain. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T : Space D} {P a b c d g h k x y z u w r t : Obj D}
    {v : Generic W K P}

theorem reached (e : Segment d k) (f : AllBelow d (chain k g)) (m : At k x y) :
    ∃ z, At g y z := by
  obtain ⟨z,q⟩ := f x (e.dom m)
  obtain ⟨u,p,l⟩ := at_chain.mp q
  exact ⟨z,e.unique p m ▸ l⟩

theorem Segment.no_change (q : Segment a g) (s : Segment b h)
    (p : Sub g h) (t : At g x y) :
    At h x y ∧ trim x g=trim x h :=
  ⟨p _ t,(q.below t).extension (s.cut _) (trim_mono _ p)⟩

theorem observe (e : Segment d k) (f : AllBelow d (chain k g)) (q : Segment a g)
    (s : Segment b h) (p : Sub g h) (m : At k x y) :
    ∃ z, At g y z ∧ At h y z ∧ trim y g=trim y h := by
  obtain ⟨z,t⟩ := reached e f m
  exact ⟨z,t,q.no_change s p t⟩

theorem new_column (e : Segment d k) (f : AllBelow d (chain k g))
    (q : Pass v a u w g) (m : At k x y) (l : before u y) (j : v.position y) :
    ∃ z, At g y z ∧ v.position z ∧ Arrow v y z u w (trim y g) ∧ Total y (trim y g) := by
  obtain ⟨z,t⟩ := reached e f m
  obtain ⟨p,h⟩ := q.protects t (.inr l) j
  exact ⟨z,t,p,⟨q.lower l,h⟩,q.toSegment.below t⟩

theorem keep_tail (f : AllBelow d (chain k g)) (cut : Limited a k) :
    AllBelow d (chain k (trim a g)) := by
  rw [chain_initial g cut]
  exact f

theorem bounded_candidate (q : Arrow v a (ordinal T) u w g)
    (t : Limit T) (old : Inside T h) (e : chain k g=h) (m : At h x w) :
    ∃ l, Arrow v a (ordinal T) u w l ∧ Limited h l ∧ Sub l g ∧ chain k l=h :=
  ⟨prune h g,q.thin m.bounds.2 old t,limited_prune _ _,prune_subset _ _,prune_keeps e⟩

theorem bounded_unique (q : Arrow v a (ordinal T) u w h) :
    Limited h h ∧ prune h h=h :=
  ⟨fun _ _ e => e.bounds.2,prune_id q.bare⟩

theorem closed_after_bounding (e : chain k g=h)
    (f : AllBelow d (chain r (chain k g))) :
    AllBelow d (chain (chain r k) (prune h g)) := by
  rw [chain_assoc,prune_keeps e,←e]
  exact f

#print axioms observe
#print axioms new_column
#print axioms bounded_candidate
end GapStudy.ThreeSort.Local.Obj.Branch
