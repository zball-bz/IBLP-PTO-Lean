import ZThree.GraphBuilders

/-! Composition and cutting commute at interior columns of a
transported route. For a partial map only the order hypothesis
is needed for that identity, not totality. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D]
    {S : Space D} {a b c g h k x y z : Obj D} {f : Obj D → Obj D}

theorem bare_of_graph (m : GraphOf a f g) : Bare g := by
  intro z d
  obtain ⟨_,_,rfl⟩ := (m _).mp d
  exact ⟨_,_,rfl⟩

theorem trim_subset (a g : Obj D) : Sub (trim a g) g :=
  (trimmed _ _).1.sub fun _ _ t => (at_trim.mp t).2

theorem prune_subset (a g : Obj D) : Sub (prune a g) g :=
  (pruned _ _).1.sub fun _ _ t => (at_prune.mp t).2

theorem trim_inside (l : Limit S) (t : Inside S a) (u : Inside S g) :
    Inside S (trim a g) := trim_mem (W:=.atLimit S l) t u

theorem prune_inside (l : Limit S) (t : Inside S a) (u : Inside S g) :
    Inside S (prune a g) := prune_mem (W:=.atLimit S l) t u

theorem chain_inside (l : Limit S) (t : Inside S g) (u : Inside S h) :
    Inside S (chain g h) := chain_mem (W:=.atLimit S l) t u

theorem trim_twice (t : before a b) : trim a (trim b g)=trim a g := by
  refine (trimmed _ _).1.eq (trimmed _ _).1 ?_
  intro x y
  rw [at_trim,at_trim,at_trim]
  exact and_congr_right fun p => and_iff_right (trans p t)

theorem chain_assoc (g h k : Obj D) : chain (chain g h) k=chain g (chain h k) := by
  refine (chained _ _).1.eq (chained _ _).1 ?_
  intro x y
  simp only [at_chain]
  exact ⟨fun ⟨_,⟨_,u,v⟩,m⟩ => ⟨_,u,_,v,m⟩,fun ⟨_,u,_,v,m⟩ => ⟨_,⟨_,u,v⟩,m⟩⟩

theorem trim_chain (a g h : Obj D) : trim a (chain g h)=chain (trim a g) h := by
  refine (trimmed _ _).1.eq (chained _ _).1 ?_
  intro x y
  simp only [at_trim,at_chain]
  exact ⟨fun ⟨u,_,v,m⟩ => ⟨_,⟨u,v⟩,m⟩,fun ⟨_,⟨u,v⟩,m⟩ => ⟨u,_,v,m⟩⟩

theorem prune_chain (a g h : Obj D) : prune a (chain g h)=chain g (prune a h) := by
  refine (pruned _ _).1.eq (chained _ _).1 ?_
  intro x y
  simp only [at_prune,at_chain]
  exact ⟨fun ⟨u,_,v,m⟩ => ⟨_,v,u,m⟩,fun ⟨_,v,u,m⟩ => ⟨u,_,v,m⟩⟩

theorem trim_prune (a b g : Obj D) : trim a (prune b g)=prune b (trim a g) := by
  refine (trimmed _ _).1.eq (pruned _ _).1 ?_
  intro x y
  simp only [at_prune,at_trim]
  tauto

theorem chain_initial (h : Obj D) (q : ∀ ⦃x y⦄, At g x y → before y b) :
    chain g (trim b h)=chain g h := by
  refine (chained _ _).1.eq (chained _ _).1 ?_
  intro x y
  simp only [at_chain,at_trim]
  exact exists_congr fun _ => and_congr_right fun u => and_iff_right (q u)

theorem prune_id (m : Bare g) : prune g g=g :=
  (pruned _ _).1.eq m fun _ _ => at_prune.trans (and_iff_right_of_imp fun t => t.bounds.2)

theorem prune_keeps (m : chain g h=k) : chain g (prune k h)=k := by
  rw [←prune_chain,←m]
  exact prune_id (chained _ _).1

theorem chain_mono (a : Sub g h) (b : Sub x y) : Sub (chain g x) (chain h y) := by
  refine (chained _ _).1.sub ?_
  intro i j t
  obtain ⟨u,m,n⟩ := at_chain.mp t
  exact at_chain.mpr ⟨u,a _ m,b _ n⟩

theorem trim_mono (a : Obj D) (u : Sub g h) : Sub (trim a g) (trim a h) :=
  (trimmed _ _).1.sub fun _ _ t =>
    at_trim.mpr ⟨(at_trim.mp t).1,u _ (at_trim.mp t).2⟩

#print axioms prune_keeps
#print axioms chain_initial
end GapStudy.ThreeSort.Local.Obj.Branch
