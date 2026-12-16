import ZThree.HigherLimit

/-! Characterization of an initial cardinal cutoff by hereditary
size. The full stage and the partial enumeration of a small object
are not required as parameters of that object. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {a b μ x : Obj D} {r : ℕ} {S T : Space D}

def Hereditary (W : Scope D) (μ x : Obj D) :=
  ∃ a, W.has a ∧ Trans a ∧ Covers W μ a ∧ mem x a

theorem Cardinal.small (p : Cardinal W μ (ordinal S)) (t : Covers W μ (ordinal T)) : T < S := by
  refine Space.lt_iff.mpr fun h => p.2.2.1 (t.sub ?_)
  intro x m
  obtain ⟨i,q⟩ := (mem_ordinal _ _).mp m
  exact (mem_ordinal _ _).mpr ⟨i.up h,q⟩

theorem Cardinal.condense (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (n : Numerical W) (p : Reservoir W μ) (d : Hereditary W μ x) : Inside S x := by
  obtain ⟨a,u,l,e,v⟩ := d
  obtain ⟨A,m,h,t⟩ := large_stage s n u
  have z : Sub a (level A) := fun _ r => (mem_level _ _).mpr (t.down r)
  obtain ⟨B,_,c,q⟩ := condense_fixed (stage_setting s n h m p) u z e l
  exact ((mem_level _ _).mp (q _ v)).up (k.small c).1

theorem Cardinal.stage (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (p : Reservoir W μ) (t : T < S) : Covers W μ (level T) := by
  have w := ordinal_lt.mpr t
  exact named_cover s p.distinct p.coding (Scope.down k.1 w) (k.2.2.2 _ w)

theorem Cardinal.hereditary (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (n : Numerical W) (p : Reservoir W μ) (l : Limit S) :
    Inside S x ↔ Hereditary W μ x := by
  refine ⟨?_,k.condense s n p⟩
  intro h
  obtain ⟨T,m,u⟩ := earlier_stage l h
  exact ⟨level T,Scope.lower_level (Scope.down k.1 (ordinal_lt.mpr m)),level_trans _,
    k.stage s p m,(mem_level _ _).mpr u⟩

theorem adj_trans (t : Trans a) (h : Sub x a) : Trans (adj a x) := by
  intro y m z p
  rcases (mem_adj _ _ _).mp m with v|rfl
  · exact (mem_adj _ _ _).mpr (.inl (t _ v _ p))
  exact (mem_adj _ _ _).mpr (.inl (h _ p))

theorem Cardinal.subset (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (n : Numerical W) (p : Reservoir W μ) (m : T < S)
    (t : W.has x) (u : Sub x (level T)) : Inside S x := by
  have h := Scope.lower_level (Scope.down k.1 (ordinal_lt.mpr m))
  exact k.condense s n p ⟨_,Scope.adj h t,adj_trans (level_trans _) u,
    covers_adj p.distinct p.coding s h t (k.stage s p m),(mem_adj _ _ _).mpr (.inr rfl)⟩

theorem Working.hc (h : Working W (r+1) (ordinal S)) :
    Inside S x ↔ Hereditary W (omegaObj D) x :=
  h.first.hereditary h.schemas h.numbers h.numbers.reservoir h.is_limit

theorem Working.subset (h : Working W (r+1) (ordinal S)) (m : T < S)
    (t : W.has x) (u : Sub x (level T)) : Inside S x :=
  h.first.subset h.schemas h.numbers h.numbers.reservoir m t u

#print axioms Cardinal.hereditary
#print axioms Working.hc
end GapStudy.ThreeSort.Local.Obj
