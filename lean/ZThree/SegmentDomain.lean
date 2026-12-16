import ZThree.Segments

/-! An initial segment of an old domain lies in every limit
stage containing that domain. Thus its graph can be carried by
an inverse collapse with that initial segment fixed pointwise.
Countable domains also bound partial graphs at high positions. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T Y : Space D} {a b c g h k x y z u v : Obj D}
    {f j : Obj D → Obj D} {r : ℕ}

theorem old_initial_part (l : Limit S) (u : Inside S a)
    (p : Sub b a) (i : Predecessors a) (k : Predecessors b) : Inside S b := by
  by_cases e : ∃ x, mem x (minus a b)
  · obtain ⟨x,m,t⟩ := least _ e
    obtain ⟨z,o⟩ := (mem_minus _ _ _).mp m
    have q : PredSet x b := by
      intro y
      constructor
      · intro h
        rcases tri y x with f|rfl|f
        · exact f
        · contradiction
        exact (o (k _ h _ f)).elim
      intro h
      by_contra n
      exact t _ h ((mem_minus _ _ _).mpr ⟨i _ z _ h,n⟩)
    rw [q.unique (fun _ => lower_iff _ _)]
    exact lower_owned (W:=.atLimit S l) (u.down z)
  have m : a=b := extensional fun y => ⟨fun h => not_not.mp fun n =>
    e ⟨_,(mem_minus _ _ _).mpr ⟨h,n⟩⟩,p _⟩
  exact m ▸ u

namespace Segment
variable (d : Segment a g)
include d

theorem dom_sub : Sub (domain g) (lowerSet a) := by
  intro x e
  obtain ⟨_,k⟩ := (mem_domain _ _).mp e
  exact (lower_iff _ _).mpr (d.dom k)

theorem initial : Predecessors (domain g) := by
  intro x e y l
  obtain ⟨_,k⟩ := (mem_domain _ _).mp e
  exact (mem_domain _ _).mpr (d.prev k _ l)

theorem resolve (t : W.has g) : ∃ f, SetMap W (domain g) f ∧ GraphOf (domain g) f g := by
  have u : ∀ x, mem x (domain g) → HasRow g x := by
    intro x e
    obtain ⟨y,p⟩ := (mem_domain _ _).mp e
    exact At.row p
  obtain ⟨f,m,k⟩ := realize_map t u (fun _ _ e => (mem_domain _ _).mpr ⟨_,e⟩)
    (fun _ _ _ e p => d.unique e p)
  refine ⟨f,m,fun z => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,y,rfl⟩ := d.bare _ h
    have e := (k _ _).mp h
    exact ⟨x,e.1,congrArg _ e.2.symm⟩
  rintro ⟨x,a,rfl⟩
  exact (k _ _).mpr ⟨a,rfl⟩

theorem covers (t : W.has g) : Covers W (domain g) g := by
  obtain ⟨f,m,k⟩ := d.resolve t
  exact (k.mapOn (b:=lowerSet g) fun _ e => (lower_iff _ _).mpr
    (k.read.mpr ⟨e,rfl⟩).bounds.2).cover (Scope.domain t) t

theorem high (w : Working W (r+1) (Obj.ordinal K)) (l : S < K)
    (t : W.has (Obj.ordinal T)) (m : FixedPos W K (Obj.ordinal T))
    (v : W.has g) (e : a=Obj.ordinal S) (z : ∀ ⦃x y⦄, At g x y → Inside T y) :
    Inside T g := by
  have p := d.dom_sub
  rw [e,lower_ordinal] at p
  have c := ((w.countable_stage (ordinal_lt.mpr l)).sub p).trans
    (d.covers v) w.numbers.omega (Scope.domain v) v
  refine m.closed w t v c ?_
  intro u h
  obtain ⟨x,y,rfl⟩ := d.bare _ h
  have b := (mem_level _ _).mp (p _ ((mem_domain _ _).mpr ⟨_,h⟩))
  exact (mem_level _ _).mpr (in_pair (m.limit w) (b.up (Space.le_trans l.1 m.large)) (z h))

end Segment
#print axioms Segment.resolve
#print axioms Segment.high
end GapStudy.ThreeSort.Local.Obj.Branch
