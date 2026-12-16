import ZThree.TermAgreement

/-! Successful values include the index stage pointwise, the
specified generators, every pair of values, every successful
application of the partial operation, and every internally
countable set of values.
-/
namespace GapStudy.ThreeSort.Local.Obj.Terms
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {a b c g h e i x y z μ : Obj D} {r : ℕ} {R : Obj D → Obj D → Prop}

structure Values (W : Scope D) (K : Space D) (a e : Obj D)
    (R : Obj D → Obj D → Prop) (g b : Obj D) : Prop where
  graph : W.has g
  target : W.has b
  range : ∀ y, mem y b ↔ ∃ i, mem i (level K) ∧ At g i y
  closed : ∀ i, mem i (level K) → ∀ y, W.has y → Computes (level K) a e R g i y → At g i y

theorem values (p : Working W (r+1) (ordinal K)) (d : PartialMap W (r+1) R)
    (w : W.has a) (u : W.has e) (q : Onto (level K) a e) :
    ∃ g b, Values W K a e R g b := by
  have v := Scope.lower_level p.first.1
  have op := operation (p.schemas.rules _ le_rfl) p.numbers d v w u q
  obtain ⟨g,h,_,l⟩ := op.master p.schemas
  obtain ⟨b,t,k⟩ := image_exists h v
  exact ⟨g,b,h,t,k,l⟩

namespace Values
variable (H : Values W K a e R g b) (p : Working W (r+1) (ordinal K))
include H p

theorem member (m : mem z (level K)) (u : W.has x) (n : ℕ) (d : n ∈ numbers)
    (t : Action (level K) a e R g z x n) : mem x b := by
  have l := ((mem_ordinal _ _).mp p.omega_lt).1
  have y := (mem_level _ _).mpr (l.down (tag_mem D n))
  have k := (level_pool p.is_limit).closed _ _ y m
  exact (H.range _).mpr ⟨_,k,H.closed _ k _ u ⟨n,d,z,(before_pair _ _).2,rfl,t⟩⟩

theorem letters : Sub (level K) b :=
  fun _ m => H.member p m (Scope.down (Scope.lower_level p.first.1) m) 0 (by decide) ⟨m,rfl⟩

theorem seeds (w : W.has a) (q : Onto (level K) a e) : Sub a b := by
  intro y m
  obtain ⟨i,l,k⟩ := q.1 _ m
  exact H.member p l (Scope.down w m) 1 (by decide) ⟨l,m,k⟩

theorem paired : Paired b := by
  intro x y h k
  obtain ⟨i,t,l⟩ := (H.range _).mp h
  obtain ⟨j,u,v⟩ := (H.range _).mp k
  have m := Scope.pair (Scope.down H.target h) (Scope.down H.target k)
  exact H.member p ((level_pool p.is_limit).closed _ _ t u) m 2 (by decide)
    ⟨i,(before_pair _ _).1,j,(before_pair _ _).2,rfl,
      _,l.bounds.2,l,_,v.bounds.2,v,rfl⟩

theorem applies (h : mem x b) (u : W.has y) (d : R x y) : mem y b := by
  obtain ⟨i,t,v⟩ := (H.range _).mp h
  exact H.member p t u 3 (by decide) ⟨_,v.bounds.2,v,d⟩

theorem lists (w : W.has c) (l : Countable W c) (k : Sub c b) : mem c b := by
  have u := Scope.lower_level p.first.1
  have d : Link W (fun x y => At g y x) := fun x y => (Mark.const H.graph).entry y x
  obtain ⟨h,t,m,q⟩ := least_values d w u fun x a => (H.range _).mp (k x a)
  obtain ⟨f,v,r,j⟩ := m.resolve t
  obtain ⟨z,y,n⟩ := v.range w
  have e := v.range_covered n p.numbers.omega w y l
  have a := p.closed y (fun x l => by
    obtain ⟨i,m,rfl⟩ := (n x).mp l
    exact j i m) e
  refine H.member p ((mem_level _ _).mpr a) w 4 (by decide) ⟨?_,?_⟩
  · intro i l
    obtain ⟨x,k,rfl⟩ := (n i).mp l
    exact ⟨_,k,q _ _ (r.read.mpr ⟨k,rfl⟩)⟩
  intro x v
  exact ⟨_,(n _).mpr ⟨_,v,rfl⟩,q _ _ (r.read.mpr ⟨v,rfl⟩)⟩

end Values
#print axioms Values.lists
#print axioms values
end GapStudy.ThreeSort.Local.Obj.Terms
