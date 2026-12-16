import ZThree.Skolem

/-! The ordinal marking a stratum is exactly the greatest ordinal
not later than the object in the production order. This gives a
bounded first-order definition of birth, with no quantification
over histories or heights. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {S T U : Space D}
    {x y i j : Obj D} {k : M.R} {a : S.Label}

def NewAt (S : Space D) (x : Obj D) := Inside S.next x ∧ ¬Inside S x

def NotAfter (x y : Obj D) := before x y ∨ x=y

def AtBirth (i x : Obj D) := Ordinal i ∧ NotAfter i x ∧
  (Ordinal x → NotAfter x i) ∧ ∀ j, before j x → Ordinal j → NotAfter j i

omit [OrderedBasis D] in
theorem NotAfter.antisymm (p : NotAfter x y) (q : NotAfter y x) : x=y := by
  rcases p with t|e
  · exact (q.resolve_left fun s => irrefl _ (trans t s)).symm
  exact e

omit [OrderedBasis D] in
theorem NotAfter.down (p : NotAfter x y) (d : Inside S y) : Inside S x :=
  p.elim d.before fun e => e.symm ▸ d

omit [OrderedBasis D] in
theorem AtBirth.maximal (h : AtBirth i x) (q : Ordinal j) (m : NotAfter j x) :
    NotAfter j i := by
  rcases m with l|rfl
  · exact h.2.2.2 _ l q
  exact h.2.2.1 q

omit [OrderedBasis D] in
theorem AtBirth.unique (p : AtBirth i x) (q : AtBirth j x) : i=j :=
  (q.maximal p.1 p.2.1).antisymm (p.maximal q.1 q.2.1)

omit [OrderedBasis D] in
theorem born_next (p : S.Born a k) : Inside (S.atPoint k).next (place S a) := by
  by_cases l : S ≤ (S.atPoint k).next
  · exact ⟨_,place_move l a⟩
  have v := Space.lt_iff.mpr l
  obtain ⟨i,h,e⟩ := Height.lt_iff_cut.mp v
  have r := (at_lt_at p.1 h).mp (Height.Lt.le_trans (S.atPoint k).rises e.1)
  exact ((born_before p h).mpr r).up e.2

omit [OrderedBasis D] in
theorem born_new (p : S.Born a k) : NewAt (S.atPoint k) (place S a) :=
  ⟨born_next p,born_out p⟩

omit [OrderedBasis D] in
theorem new_some (x : Obj D) : ∃ S, NewAt S x := by
  obtain ⟨S,a,rfl⟩ := rep x
  obtain ⟨i,h⟩ := birth a
  exact ⟨_,born_new h⟩

theorem NewAt.lower (p : NewAt S x) : NotAfter (ordinal S) x := by
  rcases tri (ordinal S) x with l|l|l
  · exact .inl l
  · exact .inr l
  exact (p.2 ((before_ordinal _ _).mp l)).elim

theorem NewAt.top (p : NewAt S x) (o : Ordinal y) (h : NotAfter y x) :
    NotAfter y (ordinal S) := by
  obtain ⟨T,rfl⟩ := all_ordinals o
  have l : T ≤ S := lt_next.mp (inside_ordinal.mp (h.down p.1))
  by_cases u : S ≤ T
  · exact .inr (ordinal_eq.mpr ⟨l,u⟩)
  exact .inl (earlier (ordinal_lt.mpr (Space.lt_iff.mpr u)))

theorem NewAt.birth (p : NewAt S x) : AtBirth (ordinal S) x :=
  ⟨ordinal_ord _,p.lower,fun o => p.top o (.inr rfl),fun _ h t => p.top t (.inl h)⟩

theorem birth_iff (S : Space D) (x : Obj D) : AtBirth (ordinal S) x ↔ NewAt S x := by
  refine ⟨fun p => ?_,NewAt.birth⟩
  obtain ⟨T,t⟩ := new_some x
  have e := ordinal_eq.mp (p.unique t.birth)
  exact ⟨t.1.up (next_mono e.2),fun h => t.2 (h.up e.1)⟩

theorem birth_ordinal (x : Obj D) : ∃ i, AtBirth i x := by
  obtain ⟨S,t⟩ := new_some x
  exact ⟨_,t.birth⟩

omit [OrderedBasis D] in
theorem born_by (p : NewAt S x) : Inside T x ↔ S < T := by
  refine ⟨fun h => Space.lt_iff.mpr fun l => p.2 (h.up l),
    fun t => p.1.up (next_le.mpr t)⟩

omit [OrderedBasis D] in
theorem born_earlier (p : NewAt S x) (q : NewAt T y) (l : S < T) : before x y :=
  outside_before ((born_by p).mpr l) q.2

theorem layer_ordinal (S : Space D) : NewAt S (ordinal S) :=
  ⟨ordinal_in _,ordinal_out _⟩

theorem AtBirth.member (p : AtBirth i x) (t : Ordinal y) :
    before x y ↔ mem i y := by
  obtain ⟨S,rfl⟩ := all_ordinals p.1
  obtain ⟨T,rfl⟩ := all_ordinals t
  exact (before_ordinal _ _).trans ((born_by ((birth_iff _ _).mp p)).trans ordinal_lt.symm)

#print axioms birth_iff
#print axioms AtBirth.member
end GapStudy.ThreeSort.Local.Obj
