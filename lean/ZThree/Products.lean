import ZThree.Pairs

/-! Products and the projection of the domain of a relation. Ordered
pairs used in the product are already present two stages above the
parameters, so no witness is lost by the restricted quantifiers. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {S : Space D}
    {x y z v : Obj D}

noncomputable section
omit [Adequate D] in
theorem Inside.next (a : Inside S x) : Inside S.next x := a.up S.le_next

theorem form_product (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S.next.next.next u ∧
      ∀ z, mem z u ↔ ∃ i j, mem i x ∧ mem j y ∧ z=pair i j := by
  obtain ⟨u,d,h⟩ := realize (p:=Clause.product) (Adequate.basis _ (by decide)) a.next.next b.next.next
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  simp (disch:=decide) only [Clause.product,On,update_self,update_of_ne]
  have q (i j) (e : Inside S.next.next z) (l : Inside S.next.next i)
      (m : Inside S.next.next j) :
      On S.next.next (update (update (values z x y) 3 i) 4 j) (Clause.pair 0 3 4) ↔
        z=pair i j := by
    rw [on_pair _ _ _ (by exact e) (by exact l) (by exact m)]
    exact pair_iff _ _ _
  constructor
  · rintro ⟨e,i,l,j,m,p,t,r⟩
    exact ⟨i,j,p,t,(q _ _ e l m).mp r⟩
  rintro ⟨i,j,p,t,rfl⟩
  have l := a.down p
  have m := b.down t
  have e := l.pair_next m
  exact ⟨e,i,l.next.next,j,m.next.next,p,t,(q _ _ e l.next.next m.next.next).mpr rfl⟩

theorem exists_product (x y : Obj D) :
    ∃ u, ∀ z, mem z u ↔ ∃ i j, mem i x ∧ mem j y ∧ z=pair i j := by
  obtain ⟨_,a,b⟩ := two x y
  obtain ⟨_,_,t⟩ := form_product a b
  exact ⟨_,t⟩

def product (x y : Obj D) := (exists_product x y).choose
theorem mem_product (z x y : Obj D) :
    mem z (product x y) ↔ ∃ i j, mem i x ∧ mem j y ∧ z=pair i j :=
  (exists_product x y).choose_spec z

theorem pair_mem_product (i j x y : Obj D) : mem (pair i j) (product x y) ↔ mem i x ∧ mem j y := by
  refine (mem_product _ _ _).trans ⟨?_,fun e => ⟨_,_,e.1,e.2,rfl⟩⟩
  rintro ⟨_,_,p,q,e⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact ⟨p,q⟩

theorem Inside.product_next (a : Inside S x) (b : Inside S y) :
    Inside S.next.next.next (product x y) := by
  obtain ⟨u,d,h⟩ := form_product a b
  exact (show u=product x y from extensional fun i => (h i).trans (mem_product _ _ _).symm) ▸ d

theorem form_domain (a : Inside S x) :
    ∃ u, Inside S.next u ∧ ∀ z, mem z u ↔ ∃ j, mem (pair z j) x := by
  obtain ⟨u,d,h⟩ := realize (p:=Clause.domain) (Adequate.basis _ (by decide)) a a
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  rw [Clause.domain,On]
  have q (i) (e : Inside S z) (l : Inside S i) :
      On S (update (values z x x) 3 i) (Clause.entry 1 0 3) ↔ mem (pair z i) x := by
    rw [on_entry _ _ _ (by exact a) (by exact e) (by exact l)]
    exact entry_iff _ _ _
  constructor
  · rintro ⟨e,i,l,t⟩
    exact ⟨i,(q i e l).mp t⟩
  rintro ⟨i,t⟩
  obtain ⟨e,l⟩ := (a.down t).pair (pair_ok z i)
  exact ⟨e,i,l,(q i e l).mpr t⟩

theorem exists_domain (x : Obj D) : ∃ u, ∀ z, mem z u ↔ ∃ j, mem (pair z j) x := by
  obtain ⟨S,a,rfl⟩ := rep x
  obtain ⟨_,_,e⟩ := form_domain (S:=S) (x:=place S a) ⟨_,rfl⟩
  exact ⟨_,e⟩

def domain (x : Obj D) := (exists_domain x).choose
theorem mem_domain (z x : Obj D) : mem z (domain x) ↔ ∃ j, mem (pair z j) x :=
  (exists_domain x).choose_spec z

end
#print axioms form_product
#print axioms form_domain
end GapStudy.ThreeSort.Local.Obj
