import ZThree.Accessible

/-! A reflection request can have an arbitrary sparse domain
below the fixed part. It has to be taken to the image of its
entire graph, with that same domain. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S A : Space D} {P G a b g h : Obj D} {φ : Query}
    {ps : List Query} {j : Obj D → Obj D}

def CompleteOn (a h : Obj D) := SingleOn a h ∧ ∀ x, mem x a → HasRow h x

def Sparse (z b g : Obj D) :=
  ∀ h, before h b → ∀ a, before a z → CompleteOn a h → At g h (chain h g)

def KeepsSparse (Z S : Space D) (j : Obj D → Obj D) :=
  ∀ ⦃a h⦄, Inside Z a → Inside S h → CompleteOn a h → Pushed j h (j h)

theorem CompleteOn.resolve (m : CompleteOn a h) : ∃ f, GraphOf a f h := by
  have k (x y) (e : At h x y) : mem x a := by
    obtain ⟨_,p,_,s⟩ := m.1.1 _ e
    exact (pair_injective s).1.symm ▸ p
  obtain ⟨f,_,t⟩ := realize_map (W:=Scope.all) (g:=h) trivial m.2 k m.1.2
  refine ⟨f,fun z => ⟨?_,?_⟩⟩
  · intro e
    obtain ⟨x,p,y,rfl⟩ := m.1.1 _ e
    exact ⟨x,p,congrArg _ ((t _ _).mp e).2.symm⟩
  rintro ⟨x,p,rfl⟩
  exact (t _ _).mpr ⟨p,rfl⟩

theorem CompleteOn.of_graph {f : Obj D → Obj D} (m : GraphOf a f h) :
    CompleteOn a h := ⟨m.single,fun _ d => (m.read.mpr ⟨d,rfl⟩).row⟩

theorem sparse_id (S A : Space D) : KeepsSparse S A id := by
  intro a h _ _ d
  obtain ⟨f,k⟩ := d.resolve
  exact Pushed.identity (bare_of_graph k)

theorem span_sparse (U : Span W K A P G φ) (e : U.Checked ps) :
    KeepsSparse U.L U.B U.j := by
  intro a h m v d
  obtain ⟨f,k⟩ := d.resolve
  have t := U.matchUp.toAlignedHull
  have w {x} (m : Inside U.L x) := t.includes U.inv U.force.data.first.1 m
  exact Pushed.of_graph k (U.inv.transports t.toCondensed e.2.1 v (m.up t.ltB.1) k
    (fun _ p => w (m.down p)) (w m))

theorem sparse_carries (u : GraphOf (level S) j g) (c : KeepsSparse A S j) :
    Sparse (ordinal A) (ordinal S) g := by
  intro h k a m e
  have z := c ((before_ordinal _ _).mp m) ((before_ordinal _ _).mp k) e
  have p : Pushed j h (chain h g) := Pushed.chain u fun _ _ q =>
    (level_order _ _).mpr (trans q.bounds.2 k)
  exact u.read.mpr ⟨(level_order _ _).mpr k,z.unique p⟩

#print axioms span_sparse
#print axioms sparse_carries
end GapStudy.ThreeSort.Local.Obj.Branch
