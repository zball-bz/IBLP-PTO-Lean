import ZThree.Pool

/-!
A successor stage costs no additional indices when its predecessor
is covered by a pair-closed pool. All new enumerating graphs are
obtained in the same limit section as the two stages and the given
graph.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {μ b : Obj D} {S : Space D}

theorem clause_cover (m : Pool μ) (u : U.has μ) (v : U.has (level S))
    (a : Covers U μ (level S)) (p : Clause) (b : Obj D) :
    Reaches U μ b (fun y => ∃ c d, Inside S c ∧ Inside S d ∧ Result S p c d y) := by
  obtain ⟨g,t,s,e⟩ := a
  let R := fun x y => ∃ i, mem i μ ∧ ∃ j, mem j μ ∧ x=pair i j ∧
    ∃ c, mem c (level S) ∧ mem (pair i c) g ∧
    ∃ d, mem d (level S) ∧ mem (pair j d) g ∧ Result S p c d y
  have k : Link U R := by
    intro X τ x y q h
    refine exMember (Mark.const u) ?_
    intro Y υ π l i r
    refine exMember (Mark.const u) ?_
    intro Z κ ρ n j w
    let b := l.trans n
    refine ((b.mark q).pair (n.mark r) w).and (exMember (Mark.const v) ?_)
    intro I ξ σ o c f
    refine ((Mark.const t).entry ((n.trans o).mark r) f).and (exMember (Mark.const v) ?_)
    intro J ζ δ z d a
    exact ((Mark.const t).entry ((o.trans z).mark w) a).and
      (result_test v p (z.mark f) a (((b.trans o).trans z).mark h))
  refine ⟨R,k,?_,?_⟩
  · rintro y _ ⟨c,d,h,w,l⟩
    have h' := (mem_level _ _).mpr h
    have w' := (mem_level _ _).mpr w
    obtain ⟨i,r,q⟩ := s _ h'
    obtain ⟨j,t,v⟩ := s _ w'
    exact ⟨_,m.closed _ _ r t,_,r,_,t,rfl,_,h',q,_,w',v,l⟩
  rintro _ _ y _ z _ ⟨i,r,j,q,rfl,c,h,b,d,l,p,f⟩ ⟨i',_,j',_,u,c',h',b',d',l',p',f'⟩
  obtain ⟨rfl,rfl⟩ := pair_injective u
  obtain rfl := e _ r _ h _ h' b b'
  obtain rfl := e _ q _ l _ l' p p'
  exact f.unique f'

theorem operations_cover (m : Pool μ) (u : U.has μ) (v : U.has (level S))
    (a : Covers U μ (level S)) (p : List Clause) (b : Obj D) :
    Reaches U μ b (fun y => mem y (level S) ∨ Adds S p y) := by
  induction p with
  | nil =>
    exact (a.reaches v b).weaken (fun _ _ h => h.resolve_right (by simp [Adds]))
  | cons p l ih =>
    refine (ih.or (clause_cover m u v a p b) m u).weaken ?_
    intro y _ q
    rw [adds_cons] at q
    tauto

theorem level_cover (m : Pool μ) (u : U.has μ) (v : U.has (level S))
    (w : U.has (level S.next)) (a : Covers U μ (level S)) :
    Covers U μ (level S.next) := by
  by_cases p : ∃ y, Inside S y
  · refine (operations_cover m u v a D.ops _).finish u w ?_
    intro x h
    by_cases t : Inside S x
    · exact .inl ((mem_level _ _).mpr t)
    exact .inr (next_result p ((mem_level _ _).mp h) t)
  have n : ∀ x, ¬Inside S x := fun _ h => p ⟨_,h⟩
  exact singleton_cover m u w fun _ _ h k =>
    extensional fun z => iff_of_false (next_empty n ((mem_level _ _).mp h) z)
      (next_empty n ((mem_level _ _).mp k) z)

#print axioms clause_cover
#print axioms level_cover
end GapStudy.ThreeSort.Local.Obj
