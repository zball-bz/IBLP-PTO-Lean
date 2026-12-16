import ZThree.Hereditary

/-! Closure of an initial cardinal segment under internally given
small sets, with a common strict stage bound on the elements. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {a b μ x : Obj D} {r : ℕ} {S T : Space D}

namespace Cardinal
variable {κ : Obj D} (k : Cardinal W μ κ)
include k

theorem smaller (o : Ordinal x) : mem x κ ↔ Covers W μ x := by
  refine ⟨k.2.2.2 _,fun c => ?_⟩
  rcases comparable o k.2.1 with m|e|m
  · exact m
  · exact (k.2.2.1 (e ▸ c)).elim
  exact (k.2.2.1 (c.sub (o.1 _ m))).elim

theorem later (s : Schemas W (r+1)) (p : Reservoir W μ)
    (m : mem x κ) : mem (adj x x) κ := by
  have v := Scope.down k.1 m
  exact (k.smaller (ord_adj (member_ord k.2.1 m))).mpr
    (covers_adj p.distinct p.coding s v v (k.2.2.2 _ m))

theorem regular (s : Schemas W (r+1)) (p : Reservoir W μ) (u : W.has a)
    (v : Covers W μ a) (t : Sub a κ) :
    ∃ b, mem b κ ∧ ∀ x, mem x a → mem x b := by
  have c := union_cover s p.coding u v fun _ m => k.2.2.2 _ (t _ m)
  have l : ∃ x, mem x κ ∧ ¬mem x (union a) := by
    by_contra! n
    exact k.2.2.1 (c.sub n)
  obtain ⟨x,d,e⟩ := l
  refine ⟨_,k.later s p d,?_⟩
  intro y m
  rw [mem_adj]
  rcases comparable (member_ord k.2.1 (t y m)) (member_ord k.2.1 d) with w|w|w
  · exact .inl w
  · exact .inr w
  exact (e ((mem_union _ _).mpr ⟨_,m,w⟩)).elim

end Cardinal

theorem Cardinal.limit (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (p : Reservoir W μ) : Limit S := by
  have v := (k.smaller (ordinal_ord (counts D))).mpr p.numbers
  refine space_limit ⟨_,v⟩ ?_
  exact fun x h => ⟨_,k.later s p h,self_adj x⟩

theorem Cardinal.common (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (p : Reservoir W μ) (u : W.has a) (m : Sub a (level S)) (v : Covers W μ a) :
    ∃ T, T < S ∧ Sub a (level T) := by
  have d : Predicate W (fun i => ∃ x, mem x a ∧ AtBirth i x) := by
    intro X τ i q
    refine exMember (Mark.const u) ?_
    intro Y υ π l x t
    exact birth_low.link (l.mark q) t
  obtain ⟨b,l,e⟩ := d.sep k.1
  have h : Sub b (ordinal S) := fun _ w => ((e _).mp w).1
  have q : Covers W μ b := by
    refine CoveredOfImage (R:=fun x i => AtBirth i x)
      (fun x i => birth_low.link i x) p.coding.1 u l v ?_ ?_
    · exact fun _ w => ((e _).mp w).2
    exact fun _ _ _ _ _ _ r t => r.unique t
  obtain ⟨z,t,w⟩ := k.regular s p l q h
  obtain ⟨T,rfl⟩ := all_ordinals (member_ord (ordinal_ord _) t)
  refine ⟨_,ordinal_lt.mp t,?_⟩
  intro x c
  obtain ⟨i,j⟩ := birth_ordinal x
  have r := (j.member (ordinal_ord S)).mp ((level_order S x).mp (m x c))
  have y := w i ((e _).mpr ⟨r,x,c,j⟩)
  exact (level_order _ _).mpr ((j.member (ordinal_ord T)).mpr y)

theorem Cardinal.closed (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (p : Reservoir W μ) (n : Numerical W)
    (u : W.has a) (m : Sub a (level S)) (v : Covers W μ a) : Inside S a := by
  obtain ⟨_,l,w⟩ := k.common s p u m v
  exact k.subset s n p l u w

theorem Working.closed (h : Working W (r+1) (ordinal S))
    (u : W.has a) (m : Sub a (level S)) (v : Countable W a) : Inside S a :=
  h.first.closed h.schemas h.numbers.reservoir h.numbers u m v

#print axioms Cardinal.common
#print axioms Working.closed
end GapStudy.ThreeSort.Local.Obj
