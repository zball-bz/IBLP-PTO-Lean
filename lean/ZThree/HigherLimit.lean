import ZThree.Condensation

/-! Arbitrarily high nonempty limit stages inside the chosen scope.
The construction takes the union of an internal sequence of
successive ordinals. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a x y : Obj D} {r : ℕ} {S : Space D}

theorem union_ordinal (h : ∀ x, mem x a → Ordinal x) : Ordinal (union a) := by
  constructor
  · intro x m y k
    obtain ⟨z,p,t⟩ := (mem_union _ _).mp m
    exact (mem_union _ _).mpr ⟨z,p,(h _ p).1 _ t _ k⟩
  intro x m
  obtain ⟨z,p,t⟩ := (mem_union _ _).mp m
  exact (h _ p).2 _ t

theorem adj_operation (W : Scope D) :
    Operation W (fun _ x y => y=adj x x) where
  test _ _ _ _ _ _ h k := (prev_low h k).grade false 1
  total _ _ _ p := ⟨_,Scope.adj p p,rfl⟩
  unique _ _ _ _ _ _ _ _ h k := h.trans k.symm

theorem space_limit (p : ∃ x, mem x (ordinal S))
    (h : ∀ x, mem x (ordinal S) → ∃ y, mem y (ordinal S) ∧ mem x y) : Limit S := by
  obtain ⟨x,v⟩ := p
  obtain ⟨i,g,_⟩ := (trace _ _).mp v
  refine ⟨⟨_,g⟩,?_⟩
  intro i k
  obtain ⟨y,a,b⟩ := h _ (ordinal_lt.mpr (at_lt k))
  obtain ⟨j,l,rfl⟩ := (trace _ _).mp a
  exact ⟨_,l,(at_lt_at k l).mp (ordinal_lt.mp b)⟩

theorem limit_upper (s : Schemas W (r+1)) (n : Numerical W)
    (u : W.has a) (p : Ordinal a) :
    ∃ S, W.has (ordinal S) ∧ Limit S ∧ mem a (ordinal S) := by
  obtain ⟨f,h,e,q⟩ := (adj_operation W).iterate n u s
  obtain ⟨b,l,k⟩ := h.range n.omega
  have g : ∀ i, Ordinal (f (natObj D i)) := by
    refine h.induct (P:=Ordinal) n (s.rules 0 (by omega))
      ((Plain.ordinal (Mark.id W)).grade false 0) (by rw [e];exact p) ?_
    intro i h
    rw [q]
    exact ord_adj h
  have ord (x) (m : mem x b) : Ordinal x := by
    obtain ⟨j,t,rfl⟩ := (k _).mp m
    obtain ⟨i,rfl⟩ := (numbers _).mp t
    exact g i
  have y (x) (m : mem x b) : mem x (union b) := by
    obtain ⟨j,t,rfl⟩ := (k _).mp m
    obtain ⟨i,rfl⟩ := (numbers _).mp t
    exact (mem_union _ _).mpr ⟨_,(k _).mpr ⟨_,nat_mem _ (D.B.succ i),rfl⟩,
      by rw [q];exact self_adj _⟩
  obtain ⟨S,v⟩ := all_ordinals (union_ordinal ord)
  have t := y a ((k _).mpr ⟨_,nat_mem _ _,e⟩)
  refine ⟨S,v.symm ▸ Scope.union l,space_limit ?_ ?_,v.symm ▸ t⟩
  · exact ⟨a,v.symm ▸ t⟩
  intro x m
  rw [v] at m ⊢
  obtain ⟨z,r,w⟩ := (mem_union _ _).mp m
  exact ⟨z,y _ r,w⟩

theorem large_stage (s : Schemas W (r+1)) (n : Numerical W) (v : W.has a) :
    ∃ S, W.has (level S) ∧ Limit S ∧ Inside S a := by
  obtain ⟨T,k,p⟩ := Scope.lower_stage v
  obtain ⟨S,l,m,u⟩ := limit_upper s n (Scope.ordinal_of_level k) (ordinal_ord _)
  exact ⟨S,Scope.lower_level l,m,p.up (ordinal_lt.mp u).1⟩

#print axioms large_stage
end GapStudy.ThreeSort.Local.Obj
