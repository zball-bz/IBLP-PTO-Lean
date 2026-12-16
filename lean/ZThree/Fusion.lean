import ZThree.Lengthen

/-! An increasing countable family of actual conditions has its
union as a common extension. The proof is internal to W, including
the countable bound on the domain ordinal.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P p q x y i j a b : Obj D}

def Compatible (a : Obj D) := ∀ p, mem p a → ∀ q, mem q a → Sub p q ∨ Sub q p

theorem domain_union (a i : Obj D) :
    mem i (domain (union a)) ↔ ∃ p, mem p a ∧ mem i (domain p) := by
  rw [mem_domain]
  constructor
  · rintro ⟨x,m⟩
    obtain ⟨p,h,t⟩ := (mem_union _ _).mp m
    exact ⟨_,h,(mem_domain _ _).mpr ⟨_,t⟩⟩
  rintro ⟨p,h,t⟩
  obtain ⟨x,m⟩ := (mem_domain _ _).mp t
  exact ⟨x,(mem_union _ _).mpr ⟨_,h,m⟩⟩

theorem subset_of_union (m : mem p a) : Sub p (union a) :=
  fun _ h => (mem_union _ _).mpr ⟨_,m,h⟩

theorem domain_cover (h : W.has a) : Covers W a (domain a) := by
  let R := fun z i => ∃ x, before x a ∧ z=pair i x
  have p : Link W R := by
    intro X τ z i l t
    refine exEarlier (Mark.const h) ?_
    intro Y υ π m x k
    exact (m.mark l).pair (m.mark t) k
  refine p.covers h (Scope.domain h) ?_ ?_
  · intro i m
    obtain ⟨x,q⟩ := (mem_domain _ _).mp m
    exact ⟨_,q,_,(At.bounds q).2,rfl⟩
  rintro _ _ i _ j _ ⟨_,_,rfl⟩ ⟨_,_,e⟩
  exact (pair_injective e).1

namespace Forcing
variable (d : Forcing W K P)
include d

theorem count (m : mem p P) : Countable W p := by
  have h := d.owned m
  exact (d.data.toWorking.small (d.length m)).trans
    ((d.mapped m).cover (Scope.domain h) h) d.data.numbers.omega (Scope.domain h) h

theorem union_ordinal (s : Sub a P) : Ordinal (domain (union a)) := by
  constructor
  · intro x m y n
    obtain ⟨p,h,l⟩ := (domain_union _ _).mp m
    exact (domain_union _ _).mpr ⟨_,h,(d.length_ord (s _ h)).1 _ l _ n⟩
  intro x m
  obtain ⟨p,h,l⟩ := (domain_union _ _).mp m
  exact (d.length_ord (s _ h)).2 _ l

theorem union_map (s : Sub a P) (l : Compatible a) :
    MapOn (domain (union a)) (bits D) (union a) := by
  have t : Typed (domain (union a)) (bits D) (union a) := by
    intro z u
    obtain ⟨p,m,h⟩ := (mem_union _ _).mp u
    obtain ⟨x,w,y,k,rfl⟩ := (d.mapped (s _ m)).1 _ h
    exact ⟨_,(domain_union _ _).mpr ⟨_,m,w⟩,_,k,rfl⟩
  refine ⟨t,?_,?_⟩
  · intro i _ x _ y _ u v
    obtain ⟨p,m,g⟩ := (mem_union _ _).mp u
    obtain ⟨q,n,h⟩ := (mem_union _ _).mp v
    rcases l _ m _ n with a|a
    · exact (d.mapped (s _ n)).unique (a _ g) h
    exact (d.mapped (s _ m)).unique g (a _ h)
  intro i m
  obtain ⟨x,v⟩ := (mem_domain _ _).mp m
  exact ⟨_,(t.read v).2,v⟩

theorem fusion (h : W.has a) (m : Countable W a) (s : Sub a P) (l : Compatible a) :
    mem (union a) P := by
  have t := d.data.toWorking
  have v := Scope.union h
  have c := countable_union t.schemas t.numbers h m fun _ p => d.count (s _ p)
  have k := c.trans (domain_cover v) t.numbers.omega v (Scope.domain v)
  exact d.intro v ((t.member_iff (d.union_ordinal s)).mpr k) (d.union_map s l)

end Forcing
#print axioms Forcing.fusion
end GapStudy.ThreeSort.Local.Obj
