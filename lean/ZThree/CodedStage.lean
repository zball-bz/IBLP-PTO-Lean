import ZThree.RegularCardinal

/-! Successor-stage enumerations with a represented pairing
relation on the index set. This includes the numerical pool, for
which literal Kuratowski pairing would leave the pool.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {μ b : Obj D} {S : Space D} {P Q : Obj D → Prop}

theorem Reaches.join (p : Reaches W μ b P) (q : Reaches W μ b Q) (m : TwoIndices μ)
    (a : Pairable W μ) : Reaches W μ b (fun y => P y ∨ Q y) := by
  obtain ⟨u,C,n⟩ := a
  obtain ⟨R,d,k,e⟩ := p
  obtain ⟨T,f,l,g⟩ := q
  obtain ⟨a,c,h,v,w⟩ := m
  let J := fun t y => ∃ i, mem i μ ∧ ((C a i t ∧ R i y) ∨ (C c i t ∧ T i y))
  have z : Link W J := by
    intro X τ t y p q
    refine exMember (Mark.const u) ?_
    intro Y υ π m i b
    exact ((n.test (Mark.const (Scope.down u h)) b (m.mark p)).and (d b (m.mark q))).or
      ((n.test (Mark.const (Scope.down u v)) b (m.mark p)).and (f b (m.mark q)))
  refine ⟨J,z,?_,?_⟩
  · rintro y s (p|q)
    · obtain ⟨i,r,t⟩ := k _ s p
      obtain ⟨_,u,b⟩ := n.total _ _ h r
      exact ⟨_,u,i,r,.inl ⟨b,t⟩⟩
    obtain ⟨i,r,t⟩ := l _ s q
    obtain ⟨_,u,b⟩ := n.total _ _ v r
    exact ⟨_,u,i,r,.inr ⟨b,t⟩⟩
  rintro t ht y s z o ⟨i,r,⟨a₁,p⟩|⟨a₁,p⟩⟩ ⟨j,r',⟨a₂,q⟩|⟨a₂,q⟩⟩
  · obtain rfl := (n.inject _ _ _ _ _ h r h r' ht a₁ a₂).2
    exact e _ r _ s _ o p q
  · exact (w (n.inject _ _ _ _ _ h r v r' ht a₁ a₂).1).elim
  · exact (w (n.inject _ _ _ _ _ v r h r' ht a₁ a₂).1.symm).elim
  obtain rfl := (n.inject _ _ _ _ _ v r v r' ht a₁ a₂).2
  exact g _ r _ s _ o p q

theorem one_operation (m : Pairable W μ) (v : W.has (level S))
    (a : Covers W μ (level S)) (p : Clause) (b : Obj D) :
    Reaches W μ b (fun y => ∃ c d, Inside S c ∧ Inside S d ∧ Result S p c d y) := by
  obtain ⟨g,t,h,e⟩ := product_cover m v v a a
  let R := fun i y => ∃ c, mem c (level S) ∧ ∃ d, mem d (level S) ∧
    ∃ z, mem z (product (level S) (level S)) ∧ z=pair c d ∧ mem (pair i z) g ∧
      Result S p c d y
  have k : Link W R := by
    intro X τ i y q w
    refine exMember (Mark.const v) ?_
    intro Y υ π r c f
    refine exMember (Mark.const v) ?_
    intro Z κ ρ n d l
    refine exMember (Mark.const (Scope.product v v)) ?_
    intro T ξ σ j z a
    let o := n.trans j
    let u := r.trans o
    exact (a.pair (o.mark f) (j.mark l)).and
      (((Mark.const t).entry (u.mark q) a).and (result_test v p (o.mark f) (j.mark l) (u.mark w)))
  refine ⟨R,k,?_,?_⟩
  · rintro y _ ⟨c,d,l,q,u⟩
    have a := (mem_level _ _).mpr l
    have v := (mem_level _ _).mpr q
    have w := (pair_mem_product _ _ _ _).mpr ⟨a,v⟩
    obtain ⟨i,r,t⟩ := h _ w
    exact ⟨_,r,c,a,d,v,_,w,rfl,t,u⟩
  rintro i t y _ z _ ⟨c,_,d,_,_,w,rfl,m,q⟩ ⟨c',_,d',_,_,w',rfl,m',q'⟩
  obtain ⟨rfl,rfl⟩ := pair_injective (e _ t _ w _ w' m m')
  exact q.unique q'

theorem coded_cover (n : TwoIndices μ) (m : Pairable W μ) (v : W.has (level S))
    (w : W.has (level S.next)) (a : Covers W μ (level S)) :
    Covers W μ (level S.next) := by
  have t (p : List Clause) :
      Reaches W μ (level S.next) (fun y => mem y (level S) ∨ Adds S p y) := by
    induction p with
    | nil => exact (a.reaches v _).weaken (fun _ _ h => h.resolve_right (by simp [Adds]))
    | cons p l ih =>
      refine (ih.join (one_operation m v a p _) n m).weaken ?_
      intro y _ q
      rw [adds_cons] at q
      tauto
  by_cases p : ∃ y, Inside S y
  · refine (t D.ops).finish m.1 w ?_
    intro x h
    by_cases u : Inside S x
    · exact .inl ((mem_level _ _).mpr u)
    exact .inr (next_result p ((mem_level _ _).mp h) u)
  have g : ∀ x, ¬Inside S x := fun _ h => p ⟨_,h⟩
  obtain ⟨i,_,k,_⟩ := n
  exact Link.covers (R:=fun _ _ => True)
    (fun p _ => (p.eq p).congr fun _ => by simp) m.1 w
    (fun _ _ => ⟨_,k,trivial⟩) fun _ _ _ h _ k _ _ =>
      extensional fun z => iff_of_false (next_empty g ((mem_level _ _).mp h) z)
        (next_empty g ((mem_level _ _).mp k) z)

#print axioms coded_cover
end GapStudy.ThreeSort.Local.Obj
