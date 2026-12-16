import ZThree.Equations

/-! Compatible partial solutions may be merged over a represented
set of witnesses. Comparison uses relative well-foundedness of the
common domain and a bounded discrepancy predicate. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b g h x y z : Obj D} {R : Obj D → Obj D → Prop}
    {Q : Obj D → Obj D → Obj D → Prop}

def Agree (g h x : Obj D) :=
  ∀ y, before y g → ∀ z, before z h → At g x y → At h x z → y=z

theorem agree_test (u : W.has g) (v : W.has h) : Predicate W (Agree g h) := by
  intro X τ x p
  refine allEarlier (Mark.const u) ?_
  intro Y υ π m y q
  refine allEarlier (Mark.const v) ?_
  intro Z κ ρ n z r
  have x' := (m.trans n).mark p
  exact ((Mark.const u).entry x' (n.mark q)).imp
    (((Mark.const v).entry x' r).imp ((n.mark q).eq r))

theorem Equations.agree (e : Equations W a R Q) (u : W.has g) (v : W.has h)
    (s : Solution a R Q g) (t : Solution a R Q h) (p : At g x y) (q : At h x z) : y=z := by
  refine e.wf.simple e.dom (agree_test u v) ?_ x (s.read p).1 y p.bounds.2 z q.bounds.2 p q
  intro i m ih j _ k _ d f
  have l : Align a R i g h := by
    intro x n r b
    constructor
    · intro w
      obtain ⟨c,a,p⟩ := (t.read f).2.1 x n r
      have o := ih x n r b w.bounds.2 c a w p
      exact o.symm ▸ p
    intro w
    obtain ⟨c,a,p⟩ := (s.read d).2.1 x n r
    have o := ih x n r c a b w.bounds.2 p w
    exact o ▸ p
  exact e.single v m (d.right u) (f.right v)
    ((e.localAt u v m (d.right u) l).mp (s.read d).2.2) (t.read f).2.2

theorem At.merge (u : mem g b) (p : At g x y) : At (union b) x y :=
  (mem_union _ _).mpr ⟨_,u,p⟩

theorem HasRow.merge (u : mem g b) (p : HasRow g x) : HasRow (union b) x := by
  obtain ⟨_,_,h⟩ := p
  exact (h.merge u).row

theorem Equations.merge (e : Equations W a R Q) (u : W.has b)
    (d : ∀ g, mem g b → Solution a R Q g) : Solution a R Q (union b) := by
  intro x _ y _ p
  obtain ⟨g,m,h⟩ := (mem_union _ _).mp p
  have t : At g x y := h
  obtain ⟨a',k,v⟩ := (d _ m).read t
  have w := Scope.down u m
  refine ⟨a',fun _ h l => (k _ h l).merge m,
    (e.localAt w (Scope.union u) a' (t.right w) ?_).mp v⟩
  intro z l r c
  refine ⟨fun p => p.merge m,?_⟩
  intro q
  obtain ⟨f,n,b⟩ := (mem_union _ _).mp q
  obtain ⟨y,_,a⟩ := k z l r
  have j := e.agree w (Scope.down u n) (d _ m) (d _ n) a b
  exact j ▸ a

theorem entry_adj {i j : Obj D} :
    At (adj g (pair x y)) i j ↔ At g i j ∨ i=x ∧ j=y := by
  refine (mem_adj _ _ _).trans (or_congr Iff.rfl ?_)
  exact ⟨pair_injective,fun e => congrArg₂ pair e.1 e.2⟩

theorem Equations.add (e : Equations W a R Q) (u : W.has g) (s : Solution a R Q g)
    (h : mem x a) (d : Sufficient a R g x) (k : ¬HasRow g x)
    (v : W.has y) (t : Q g x y) :
    Solution a R Q (adj g (pair x y)) := by
  let c := adj g (pair x y)
  have p : W.has c := Scope.adj u (Scope.pair (Scope.down e.dom h) v)
  have l (i) (b : Sufficient a R g i) : Align a R i g c := by
    intro z m n w
    exact ⟨fun f => entry_adj.mpr (.inl f),fun f => (entry_adj.mp f).resolve_right
      fun q => k (q.1 ▸ b z m n)⟩
  have q (i) (b : Sufficient a R g i) : Sufficient a R c i := by
    intro z m n
    obtain ⟨w,_,f⟩ := b z m n
    exact ((l _ b _ m n _).mp f).row
  intro i _ j _ w
  rcases entry_adj.mp w with a|⟨rfl,rfl⟩
  · obtain ⟨m,b,r⟩ := s.read a
    exact ⟨m,q _ b,(e.localAt u p m (a.right u) (l _ b)).mp r⟩
  exact ⟨h,q _ d,(e.localAt u p h v (l _ d)).mp t⟩

#print axioms Equations.agree
#print axioms Equations.merge
#print axioms Equations.add
end GapStudy.ThreeSort.Local.Obj
