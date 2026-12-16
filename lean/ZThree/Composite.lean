import ZThree.Projection

/-! Relation composition and coordinate tests. The finite menu
lists all the operations used in these proofs. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {S : Space D}
    {x y z v : Obj D}

noncomputable section

theorem form_comp (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S.next.next.next u ∧
      ∀ z, mem z u ↔ ∃ i j k, mem (pair i j) x ∧ mem (pair j k) y ∧ z=pair i k := by
  obtain ⟨u,d,h⟩ := realize (p:=Clause.composite) (Adequate.basis _ (by decide)) a.next.next b.next.next
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  let T := S.next.next
  let body (i j k : Obj D) := update (update (update (values z x y) 3 i) 4 j) 5 k
  have q (i j k : Obj D) (e : Inside T z) (l : Inside T i) (m : Inside T j) (n : Inside T k) :
      (On T (body i j k) (Clause.entry 1 3 4) ∧ On T (body i j k) (Clause.entry 2 4 5) ∧
        On T (body i j k) (Clause.pair 0 3 5)) ↔
        mem (pair i j) x ∧ mem (pair j k) y ∧ z=pair i k := by
    rw [on_entry _ _ _ (by exact a.next.next) (by exact l) (by exact m),
      on_entry _ _ _ (by exact b.next.next) (by exact m) (by exact n),
      on_pair _ _ _ (by exact e) (by exact l) (by exact n)]
    exact and_congr (entry_iff _ _ _) (and_congr (entry_iff _ _ _) (pair_iff _ _ _))
  simp only [Clause.composite,On]
  constructor
  · rintro ⟨e,i,l,j,m,k,n,w⟩
    exact ⟨i,j,k,(q i j k e l m n).mp w⟩
  rintro ⟨i,j,k,p,r,t⟩
  obtain ⟨l,m⟩ := (a.down p).pair (pair_ok _ _)
  have n := ((b.down r).pair (pair_ok _ _)).2
  have e := t.symm ▸ l.pair_next n
  exact ⟨e,i,l.next.next,j,m.next.next,k,n.next.next,
    (q i j k e l.next.next m.next.next n.next.next).mpr ⟨p,r,t⟩⟩

theorem composite (x y : Obj D) :
    ∃ u, ∀ z, mem z u ↔ ∃ i j k, mem (pair i j) x ∧ mem (pair j k) y ∧ z=pair i k := by
  obtain ⟨_,a,b⟩ := two x y
  obtain ⟨_,_,k⟩ := form_comp a b
  exact ⟨_,k⟩

def Atom (D : Basis M) (f : Obj D → Obj D → Prop) : Prop :=
  ∃ g : ℕ → ℕ → Clause, Clause.atom g ∈ D.ops ∧
    ∀ S : Space D, ∀ σ : ℕ → Obj D, On S σ (g 3 4) ↔ f (σ 3) (σ 4)

theorem Atom.eq (D : Basis M) [Adequate D] : Atom D Eq :=
  ⟨Clause.eq,Adequate.basis _ (by decide),fun _ _ => Iff.rfl⟩
theorem Atom.mem (D : Basis M) [Adequate D] : Atom D Obj.mem :=
  ⟨Clause.mem,Adequate.basis _ (by decide),fun _ _ => Iff.rfl⟩
theorem Atom.earlier (D : Basis M) [Adequate D] : Atom D before :=
  ⟨Clause.earlier,Adequate.basis _ (by decide),fun _ _ => Iff.rfl⟩

theorem form_test (a : Inside S x) (b : Inside S y)
    {f : Obj D → Obj D → Prop} (e : Atom D f) :
    ∃ u, Inside S.next u ∧ ∀ z, mem z u ↔
      ∃ i j, mem (pair z i) x ∧ mem (pair z j) y ∧ f i j := by
  obtain ⟨g,l,w⟩ := e
  obtain ⟨u,d,h⟩ := realize l a b
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  let body (i j : Obj D) := update (update (values z x y) 3 i) 4 j
  have q (i j : Obj D) (e : Inside S z) (l : Inside S i) (m : Inside S j) :
      (On S (body i j) (Clause.entry 1 0 3) ∧ On S (body i j) (Clause.entry 2 0 4) ∧
        On S (body i j) (g 3 4)) ↔
        mem (pair z i) x ∧ mem (pair z j) y ∧ f i j := by
    rw [on_entry _ _ _ (by exact a) (by exact e) (by exact l),
      on_entry _ _ _ (by exact b) (by exact e) (by exact m)]
    exact and_congr (entry_iff _ _ _) (and_congr (entry_iff _ _ _) (w _ _))
  simp only [Clause.atom,On]
  constructor
  · rintro ⟨e,i,l,j,m,t⟩
    exact ⟨i,j,(q i j e l m).mp t⟩
  rintro ⟨i,j,p,r,t⟩
  obtain ⟨e,l⟩ := (a.down p).pair (pair_ok _ _)
  have m := ((b.down r).pair (pair_ok _ _)).2
  exact ⟨e,i,l,j,m,(q i j e l m).mpr ⟨p,r,t⟩⟩

theorem test {f : Obj D → Obj D → Prop} (e : Atom D f) (x y : Obj D) :
    ∃ u, ∀ z, mem z u ↔ ∃ i j, mem (pair z i) x ∧ mem (pair z j) y ∧ f i j := by
  obtain ⟨_,a,b⟩ := two x y
  obtain ⟨_,_,k⟩ := form_test a b e
  exact ⟨_,k⟩

end
#print axioms composite
#print axioms test
end GapStudy.ThreeSort.Local.Obj
