import ZThree.TermPool

/-! Finite combinations of existential partial operations can be
handled by one tagged operation. The closure also contains all
points of the small stage and every countable subset given in W.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {a t x y z : Obj D} {r : ℕ}
    {R L : Obj D → Obj D → Prop} {P Q : Obj D → Prop}

structure Rich (W : Scope D) (K : Space D) (b : Obj D) : Prop where
  has : W.has b
  small : Sub (level K) b
  pair : Paired b
  count : ∀ c, W.has c → Countable W c → Sub c b → mem c b

def Closes (W : Scope D) (b : Obj D) (R : Obj D → Obj D → Prop) :=
  ∀ x, mem x b → ∀ y, W.has y → R x y → mem y b

theorem rich_closure (p : Prepared W (r+1) K) (d : PartialMap W (r+1) R) (u : W.has a) :
    ∃ b, Rich W K b ∧ Sub a b ∧ Closes W b R := by
  obtain ⟨e,m,k⟩ := p.cover _ u
  have t := p.toWorking
  obtain ⟨g,b,l⟩ := Terms.values t d u m k
  exact ⟨b,⟨l.target,l.letters t,l.paired t,fun _ => l.lists t⟩,
    l.seeds t u k,fun _ a _ => l.applies t a⟩

def TaggedOp (n : ℕ) (R : Obj D → Obj D → Prop) (x y : Obj D) :=
  ∃ z, before z x ∧ x=pair (Terms.tag D n) z ∧ R z y

def SumOp (R L : Obj D → Obj D → Prop) (x y : Obj D) :=
  TaggedOp 0 R x y ∨ TaggedOp 1 L x y

theorem tagged_test (s : Rules W r) (n : Numerical W) (p : PartialMap W r R) (j : ℕ) :
    Grade W false r (TwoArgs D) (fun w => TaggedOp j R w.1 w.2) := by
  refine s.existsPart true (Mark.left W) ?_
  intro X τ π m z h
  have u := Mark.const (τ:=τ) (Scope.down n.omega (Terms.tag_mem _ j))
  exact s.both ((Plain.pair (m.pull (Mark.left W)) u h).grade _ _) (p.read h (m.pull (Mark.right W)))

theorem PartialMap.sum (s : Rules W r) (n : Numerical W)
    (p : PartialMap W r R) (q : PartialMap W r L) : PartialMap W r (SumOp R L) := by
  refine ⟨s.either (tagged_test s n p 0) (tagged_test s n q 1),?_⟩
  rintro _ y z m v w (⟨i,fi,rfl,h⟩|⟨i,fi,rfl,h⟩) (⟨j,_,e,k⟩|⟨j,_,e,k⟩)
  · obtain rfl := (pair_injective e).2
    exact p.unique (Scope.lower m fi) v w h k
  · exact (Nat.zero_ne_one (Terms.tag_injective _ (pair_injective e).1)).elim
  · exact (Nat.zero_ne_one (Terms.tag_injective _ (pair_injective e).1.symm)).elim
  obtain rfl := (pair_injective e).2
  exact q.unique (Scope.lower m fi) v w h k

theorem Rich.tags (w : Working W (r+1) (ordinal K)) (h : Rich W K t) (j : ℕ) :
    mem (Terms.tag D j) t :=
  h.small _ ((mem_level _ _).mpr (((mem_ordinal _ _).mp w.omega_lt).1.down (Terms.tag_mem D j)))

theorem Closes.sum (w : Working W (r+1) (ordinal K))
    (h : Rich W K t) (q : Closes W t (SumOp R L)) : Closes W t R ∧ Closes W t L :=
  ⟨fun _ m _ u v => q _ (h.pair _ _ (h.tags w 0) m) _ u
      (.inl ⟨_,(before_pair _ _).2,rfl,v⟩),
    fun _ m _ u v => q _ (h.pair _ _ (h.tags w 1) m) _ u
      (.inr ⟨_,(before_pair _ _).2,rfl,v⟩)⟩

def Require (W : Scope D) (K : Space D) (r : ℕ) (P : Obj D → Prop) :=
  ∃ R, PartialMap W r R ∧ ∀ t, Rich W K t → Closes W t R → P t

theorem Require.weaken (p : Require W K r P)
    (e : ∀ t, Rich W K t → P t → Q t) : Require W K r Q := by
  obtain ⟨R,d,h⟩ := p
  exact ⟨_,d,fun t u v => e _ u (h _ u v)⟩

theorem Require.and (s : Working W (r+1) (ordinal K)) (p : Require W K (r+1) P)
    (q : Require W K (r+1) Q) :
    Require W K (r+1) (fun t => P t ∧ Q t) := by
  obtain ⟨R,d,h⟩ := p
  obtain ⟨L,e,l⟩ := q
  refine ⟨_,d.sum (s.schemas.rules _ le_rfl) s.numbers e,?_⟩
  intro t v c
  have m := Closes.sum s v c
  exact ⟨h _ v m.1,l _ v m.2⟩

theorem Require.realize (s : Prepared W (r+1) K) (p : Require W K (r+1) P)
    (u : W.has a) : ∃ b, Rich W K b ∧ Sub a b ∧ P b := by
  obtain ⟨R,d,k⟩ := p
  obtain ⟨b,h,c,t⟩ := rich_closure s d u
  exact ⟨b,h,c,k _ h t⟩

#print axioms Require.realize
#print axioms Require.and
end GapStudy.ThreeSort.Local.Obj
