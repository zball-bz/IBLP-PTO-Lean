import ZThree.StaticClause

/-! Inspecting a function graph with a prescribed domain without
naming its range. This is the part of reflection needed to recover
the full value of a transported graph, including graph members that
were not separately listed among the parameters. -/
namespace GapStudy.ThreeSort.Local
open Function Space
namespace Clause

def graphShape : Clause :=
  all 2 (imp (.mem 2 0) (.ex 3 (.and (.mem 3 1) (.ex 4 (pair 2 3 4)))))

def graphUnique : Clause :=
  all 2 (all 3 (all 4 (imp (entry 0 2 3) (imp (entry 0 2 4) (.eq 3 4)))))

def operator : Clause := .and graphShape graphUnique
end Clause

namespace Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {S : Space D} {x y z g a : Obj D} {f : Obj D → Obj D}

def SingleOn (a g : Obj D) :=
  (∀ u, mem u g → ∃ x, mem x a ∧ ∃ y, u=pair x y) ∧
   ∀ x y z, At g x y → At g x z → y=z

theorem GraphOf.single (h : GraphOf a f g) : SingleOn a g := by
  refine ⟨?_,fun _ _ _ p q => (h.read.mp p).2.symm.trans (h.read.mp q).2⟩
  intro u m
  obtain ⟨x,c,rfl⟩ := (h _).mp m
  exact ⟨x,c,_,rfl⟩

theorem graph_shape (p : Inside S g) (q : Inside S a) :
    On S (values g a z) Clause.graphShape ↔
      ∀ u, mem u g → ∃ x, mem x a ∧ ∃ y, u=pair x y := by
  rw [Clause.graphShape,on_all]
  let σ := fun u x y => update (update (update (values g a z) 2 u) 3 x) 4 y
  have h (u x y) (l : Inside S u) (k : Inside S x) (m : Inside S y) :
      On S (σ u x y) (Clause.pair 2 3 4) ↔ u=pair x y := by
    rw [on_pair _ _ _ (by exact l) (by exact k) (by exact m)]
    exact pair_iff _ _ _
  simp (disch:=decide) only [on_imp,On,update_self,update_of_ne]
  constructor
  · intro t u m
    obtain ⟨x,d,w,y,b,e⟩ := t u (p.down m) m
    exact ⟨x,w,y,(h _ _ _ (p.down m) d b).mp e⟩
  rintro t u l m
  obtain ⟨x,w,y,rfl⟩ := t u m
  have b := (l.pair (pair_ok _ _)).2
  exact ⟨x,q.down w,w,y,b,(h _ _ _ l (q.down w) b).mpr rfl⟩

theorem graph_unique (p : Inside S g) :
    On S (values g a z) Clause.graphUnique ↔ ∀ x y z, At g x y → At g x z → y=z := by
  let σ := fun x y w => update (update (update (values g a z) 2 x) 3 y) 4 w
  have h (x y w) (l : Inside S x) (k : Inside S y) (m : Inside S w) :
      On S (σ x y w) ((Clause.entry 0 2 3).imp ((Clause.entry 0 2 4).imp (.eq 3 4))) ↔
      (At g x y → At g x w → y=w) := by
    rw [on_imp,on_imp,on_entry _ _ _ (by exact p) (by exact l) (by exact k),
      on_entry _ _ _ (by exact p) (by exact l) (by exact m)]
    exact imp_congr (entry_iff _ _ _) (imp_congr (entry_iff _ _ _) Iff.rfl)
  simp only [Clause.graphUnique,on_all]
  constructor
  · intro t x y w u v
    have b := (p.down u).pair (pair_ok _ _)
    have c := (p.down v).pair (pair_ok _ _)
    exact (h _ _ _ b.1 b.2 c.2).mp (t _ b.1 _ b.2 _ c.2) u v
  exact fun t _ l _ k _ m => (h _ _ _ l k m).mpr (t _ _ _)

theorem operator_iff (p : Inside S g) (q : Inside S a) :
    On S (values g a z) Clause.operator ↔ SingleOn a g :=
  and_congr (graph_shape p q) (graph_unique p)

theorem entry_at (p : Inside S g) (u : Inside S x) (v : Inside S y) :
    On S (values g x y) (Clause.entry 0 1 2) ↔ At g x y :=
  (on_entry 0 1 2 (σ:=values g x y) p u v).trans (entry_iff _ _ _)

#print axioms operator_iff
end Obj
end GapStudy.ThreeSort.Local
