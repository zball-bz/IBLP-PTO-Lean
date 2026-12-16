import ZThree.Synchronize

/-! A stage closed under total numerical sequences is also closed
under all internally countable subsets of itself. The empty subset
is handled separately. A partial enumeration is totalized without
changing any of its already defined values.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {K A S : Space D} {a b c g x y z : Obj D} {r : ℕ}

def Surjects (a b g : Obj D) := MapOn a b g ∧ Onto a b g

theorem Covers.total (h : Covers W a b) (u : W.has a) (v : W.has b)
    (n : ∃ x, mem x b) : ∃ g, W.has g ∧ Surjects a b g := by
  obtain ⟨g,t,k,l⟩ := h
  obtain ⟨z,w⟩ := n
  let R := fun i y => At g i y ∨ (y=z ∧ ¬∃ x, mem x b ∧ At g i x)
  have d : Link W R := by
    intro X τ i y p q
    refine ((Mark.const t).entry p q).or
      ((q.eq (Mark.const (Scope.down v w))).and (Fast.neg (exMember (Mark.const v) ?_)))
    intro Y υ π m x h
    exact (Mark.const t).entry (m.mark p) h
  have s (i) (_ : mem i a) : ∃ y, mem y b ∧ R i y := by
    by_cases e : ∃ x, mem x b ∧ At g i x
    · obtain ⟨x,r,h⟩ := e
      exact ⟨_,r,.inl h⟩
    exact ⟨_,w,.inr ⟨rfl,e⟩⟩
  have m (i) (t : mem i a) (x) (h : mem x b) (y) (q : mem y b) (p : R i x) (e : R i y) :
      x=y := by
    rcases p with p|⟨r,u⟩ <;> rcases e with e|⟨d,f⟩
    · exact l _ t _ h _ q p e
    · exact (f ⟨_,h,p⟩).elim
    · exact (u ⟨_,q,e⟩).elim
    exact r.trans d.symm
  obtain ⟨f,c,p,e⟩ := graph_of_link d u v s m
  refine ⟨_,c,p,?_,p.2.1⟩
  intro x q
  obtain ⟨i,t,h⟩ := k _ q
  exact ⟨_,t,(e _ _).mpr ⟨t,q,.inl h⟩⟩

theorem image_exists (h : W.has g) (u : W.has a) :
    ∃ b, W.has b ∧ ∀ y, mem y b ↔ ∃ i, mem i a ∧ At g i y := by
  have d : Predicate W (fun y => ∃ i, mem i a ∧ At g i y) := by
    intro X τ y k
    refine exMember (Mark.const u) ?_
    intro Y υ π m i p
    exact (Mark.const h).entry p (m.mark k)
  obtain ⟨b,v,l⟩ := d.sep (Scope.union (Scope.union h))
  refine ⟨_,v,fun y => (l _).trans (and_iff_right_of_imp ?_)⟩
  exact fun ⟨_,_,t⟩ => (union_pair t).2

theorem Surjects.range_in (p : Surjects a b g) (h : W.has g) (u : W.has a) : W.has b := by
  obtain ⟨c,v,e⟩ := image_exists h u
  have t : c=b := extensional fun _ => (e _).trans
    ⟨fun ⟨_,_,q⟩ => (p.1.1.read q).2,p.2.1 _⟩
  exact t ▸ v

theorem Sealed.closed (h : Sealed W (level S)) (l : Limit S) (o : Inside S (omegaObj D))
    (n : Numerical W) (u : W.has a) (t : Countable W a) (d : Sub a (level S)) :
    Inside S a := by
  by_cases p : ∃ x, mem x a
  · obtain ⟨g,v,q⟩ := t.total n.omega u p
    have w := (mem_level _ _).mp (h g v (q.1.extend_target d))
    exact q.range_in (W:=.atLimit S l) w o
  have e : natObj D D.B.zero=a :=
    extensional fun z => iff_of_false (nat_zero _) (fun h => p ⟨z,h⟩)
  exact e ▸ o.down (nat_mem _ _)

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D} {a : Obj D} {r : ℕ}

theorem High.closes (h : High W K (Obj.ordinal S))
    (w : Working W (r+1) (Obj.ordinal K)) (s : W.has (Obj.ordinal S))
    (u : W.has a) (t : Countable W a) (d : Sub a (level S)) : Inside S a := by
  obtain ⟨l,p,z⟩ := (high_iff s).mp h
  exact z.closed l (((mem_ordinal _ _).mp w.omega_lt).1.up p.1) w.numbers u t d

theorem Working.full_list (h : Working W (r+1) (Obj.ordinal K)) (p : Inside K a)
    (n : ∃ x, mem x a) : ∃ g, Inside K g ∧ Surjects (omegaObj D) a g := by
  have v := ((mem_ordinal _ _).mp h.omega_lt).1
  exact Covers.total (W:=.atLimit K h.is_limit) (h.count_graph p) v p n

#print axioms High.closes
#print axioms Working.full_list
end GapStudy.ThreeSort.Local.Obj
