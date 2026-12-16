import ZThree.ProgramStep

/-! A finite trace suffices for each successful primitive
recursion input. No assumption is made about the totality of
its two subprograms. -/
namespace GapStudy.ThreeSort.Local.Obj.ProgramRead
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {x y z v : X → Obj D}
    {R S : Obj D → Obj D → Prop} {a b f i j g : Obj D}

def Trace (R S : Obj D → Obj D → Prop) (a g : Obj D) :=
  ∀ i, Here i → ∀ v, Here v → At g i v →
    (i=natObj D D.B.zero ∧ R a v) ∨ ∃ j, Here j ∧ ∃ u, Here u ∧
      Prev j i ∧ At g j u ∧ Recur S a j u v

def Loop (R S : Obj D → Obj D → Prop) (a i v : Obj D) :=
  ∃ g, mem g (level (counts D)) ∧ Trace R S a g ∧ At g i v

theorem trace_test (n : Numerical W) (p : LocalRelation W R) (q : LocalRelation W S)
    (a : Mark W τ x) (g : Mark W τ y) : Plain W τ (fun w => Trace R S (x w) (y w)) := by
  refine Plain.forallPart false (Mark.const n.omega) ?_
  intro Y υ π m i h
  refine Plain.forallPart false (Mark.const n.omega) ?_
  intro Z κ ρ l v k
  let e := m.trans l
  have j := l.pull h
  have r := e.pull g
  have u := e.pull a
  refine (Plain.entry r j k).imp
    (((Plain.eq j (Mark.const n.zero)).and (p u k)).or
      (Plain.existsPart false (Mark.const n.omega) ?_))
  intro I ξ σ t d c
  refine Plain.existsPart false (Mark.const n.omega) ?_
  intro J ζ δ b y f
  let w := t.trans b
  exact (prev_low (b.pull c) (w.pull j)).and
    ((Plain.entry (w.pull r) (b.pull c) f).and (recur_test n q (w.pull u) (b.pull c) f (w.pull k)))

theorem loop_test (n : Numerical W) (p : LocalRelation W R) (q : LocalRelation W S)
    (a : Mark W τ x) (i : Mark W τ y) (v : Mark W τ z) :
    Plain W τ (fun w => Loop R S (x w) (y w) (z w)) := by
  refine Plain.existsPart false (Mark.const n.finite) ?_
  intro Y υ π m g l
  exact (trace_test n p q (m.pull a) l).and (Plain.entry l (m.pull i) (m.pull v))

theorem Loop.start (p : Here b) (h : R a b) : Loop R S a (natObj D D.B.zero) b := by
  let o := natObj D D.B.zero
  let l := counts_limit D
  have m : Inside (counts D) o := nat_inside _ _
  have w : Inside (counts D) b := ((mem_ordinal _ _).mp p).1
  refine ⟨adj o (pair o b),(mem_level _ _).mpr (in_adj l m (in_pair l m w)),?_,
    entry_adj.mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i _ v _ q
  rcases entry_adj.mp q with d|⟨rfl,rfl⟩
  · exact (nat_zero _ d).elim
  exact .inl ⟨rfl,h⟩

theorem Loop.continue' (p : Loop R S a i b) (u : Here i) (v : Here b)
    (t : Here j) (w : Here f) (e : Prev i j) (h : Recur S a i b f) :
    Loop R S a j f := by
  obtain ⟨g,k,d,m⟩ := p
  let l := counts_limit D
  have y : Inside (counts D) j := ((mem_ordinal _ _).mp t).1
  have z : Inside (counts D) f := ((mem_ordinal _ _).mp w).1
  refine ⟨adj g (pair j f),(mem_level _ _).mpr
    (in_adj l ((mem_level _ _).mp k) (in_pair l y z)),?_,entry_adj.mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i' x v' r q
  rcases entry_adj.mp q with p|⟨rfl,rfl⟩
  · rcases d _ x _ r p with s|⟨y,a,z,b,t,l,w⟩
    · exact .inl s
    exact .inr ⟨y,a,z,b,t,entry_adj.mpr (.inl l),w⟩
  exact .inr ⟨_,u,_,v,e,entry_adj.mpr (.inl m),h⟩

#print axioms loop_test
#print axioms Loop.continue'
end GapStudy.ThreeSort.Local.Obj.ProgramRead
