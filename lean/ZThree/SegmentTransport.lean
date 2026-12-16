import ZThree.SegmentDomain

/-! Literal transport of initial partial functions. The two
operator and entry clauses already used in the inverse collapse
suffice. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T A B L Z : Space D} {a b g h p q t P G : Obj D}
    {f j : Obj D → Obj D} {φ : Query} {ps : List Query}

def Pushed (j : Obj D → Obj D) (g h : Obj D) :=
  exactGraph (fun x z => ∃ y, At g x y ∧ j y=z) h

theorem Pushed.of_graph (k : GraphOf a f g) (l : GraphOf a (j ∘ f) h) :
    Pushed j g h := by
  refine ⟨bare_of_graph l,fun x z => l.read.trans ?_⟩
  exact ⟨fun ⟨e,s⟩ => ⟨_,k.read.mpr ⟨e,rfl⟩,s⟩,
    fun ⟨y,p,q⟩ => ⟨(k.read.mp p).1,(congrArg j (k.read.mp p).2).trans q⟩⟩

theorem Pushed.identity (c : Bare g) : Pushed id g g :=
  ⟨c,fun _ _ => ⟨fun e => ⟨_,e,rfl⟩,fun ⟨_,e,h⟩ => h ▸ e⟩⟩

theorem Pushed.chain (k : GraphOf a j h) (t : ∀ ⦃x y⦄, At g x y → mem y a) :
    Pushed j g (Branch.chain g h) := by
  refine ⟨(chained _ _).1,fun x z => at_chain.trans ?_⟩
  exact exists_congr fun _ => and_congr_right fun v =>
    k.read.trans (and_iff_right (t v))

theorem transported (C : AlignedHull W K A B L P t f q)
    (J : Lift W B t f j) (p : W.has (ordinal K)) (h : GraphCare (level A) t)
    (z : Inside L a) (u : Inside B g) (m : Segment a g) :
    Pushed j g (j g) := by
  have r := lower_owned (W:=Scope.atLimit L C.limitL) z
  have d : Predecessors (lowerSet a) :=
    fun _ x _ y => (lower_iff _ _).mpr (trans y ((lower_iff _ _).mp x))
  have l := old_initial_part C.limitL r m.dom_sub d m.initial
  obtain ⟨b,_,e⟩ := m.resolve (W:=Scope.all) trivial
  exact Pushed.of_graph e (J.transports C.toCondensed h u (l.up C.ltB.1) e
    (fun _ w => C.includes J p (l.down w)) (C.includes J p l))

def KeepsMaps (Z S : Space D) (j : Obj D → Obj D) :=
  ∀ ⦃a g⦄, Inside Z a → Inside S g → Segment a g → Pushed j g (j g)

def StrictMap (S : Space D) (j : Obj D → Obj D) :=
  (∀ ⦃x y⦄, Inside S x → Inside S y → before x y → before (j x) (j y)) ∧
  ∀ ⦃x⦄, Inside S x → Ordinal x → Ordinal (j x)

theorem span_keeps (U : Span W K A P G φ) (m : U.Checked ps) :
    KeepsMaps U.L U.B U.j :=
  fun _ _ a g b => transported U.matchUp.toAlignedHull U.inv
    U.force.data.first.1 m.2.1 a g b

theorem span_strict (U : Span W K A P G φ) : StrictMap U.B U.j :=
  ⟨fun _ _ a b => (U.inv.order U.matchUp.toCondensed a b).mpr,
    fun _ a => (U.inv.ord_iff U.matchUp.toCondensed a).mpr⟩

theorem StrictMap.total (s : StrictMap S j) (p : GraphOf (level S) j g) :
    Total (ordinal S) g := by
  have k : ∀ x y, At g x y ↔ Inside S x ∧ j x=y :=
    fun _ _ => p.read.trans (and_congr (mem_level _ _) Iff.rfl)
  refine ⟨⟨bare_of_graph p,fun _ _ e => (before_ordinal _ _).mpr ((k _ _).mp e).1,
    fun _ _ _ l m => ((k _ _).mp l).2.symm.trans ((k _ _).mp m).2,?_,?_,?_⟩,?_⟩
  · intro x y a z b
    exact ⟨_,(k _ _).mpr ⟨((k _ _).mp a).1.before b,rfl⟩⟩
  · intro x y u v m n a
    obtain ⟨i,rfl⟩ := (k _ _).mp m
    obtain ⟨l,rfl⟩ := (k _ _).mp n
    exact s.1 i l a
  · intro x y e p
    obtain ⟨i,rfl⟩ := (k _ _).mp e
    exact s.2 i p
  exact fun _ z => ⟨_,(k _ _).mpr ⟨(before_ordinal _ _).mp z,rfl⟩⟩

#print axioms transported
#print axioms span_strict
end GapStudy.ThreeSort.Local.Obj.Branch
