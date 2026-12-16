import ZThree.SetRecursion

/-! A concrete application of the recursion theorem. The value
at a node is the set of all earlier values connected by its input
relation. No extensionality of the input graph is required. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a g h x y z : Obj D} {R : Obj D → Obj D → Prop}
    {X : Type} {τ : Input D X} {f i j : X → Obj D}

def Hit (a : Obj D) (R : Obj D → Obj D → Prop) (g x z : Obj D) :=
  ∃ t, mem t a ∧ R t x ∧ At g t z

def CollapseStep (a : Obj D) (R : Obj D → Obj D → Prop) (g x y : Obj D) :=
  ∀ z, mem z y ↔ Hit a R g x z

theorem hit_plain (v : W.has a) (d : LocalRelation W R)
    (s : Mark W τ f) (u : Mark W τ i) (l : Mark W τ j) :
    Plain W τ (fun w => Hit a R (f w) (i w) (j w)) := by
  refine Plain.existsPart false (Mark.const v) ?_
  intro Y υ π m x t
  exact (d t (m.pull u)).and (Plain.entry (m.pull s) t (m.pull l))

theorem Hit.bound (h : Hit a R g x z) : before z g := by
  obtain ⟨_,_,_,t⟩ := h
  exact t.bounds.2

theorem collapse_step (v : W.has a) (d : LocalRelation W R)
    (s : Mark W τ f) (u : Mark W τ i) (l : Mark W τ j) :
    Plain W τ (fun w => CollapseStep a R (f w) (i w) (j w)) := by
  have p : Plain W τ (fun w => ∀ z, mem z (j w) → Hit a R (f w) (i w) z) := by
    refine Plain.forallPart false l ?_
    intro Y υ π m z t
    exact hit_plain v d (m.pull s) (m.pull u) t
  have q : Plain W τ (fun w => ∀ z, before z (f w) →
      Hit a R (f w) (i w) z → mem z (j w)) := by
    refine Plain.forallPart true s ?_
    intro Y υ π m z t
    exact (hit_plain v d (m.pull s) (m.pull u) t).imp (Plain.mem t (m.pull l))
  exact (p.and q).congr fun _ =>
    ⟨fun ⟨m,k⟩ z => ⟨m z,fun l => k _ l.bound l⟩,
     fun h => ⟨fun _ => (h _).mp,fun _ _ => (h _).mpr⟩⟩

theorem collapse_exists (v : W.has a) (d : LocalRelation W R) (s : W.has g) (u : W.has x) :
    ∃ y, W.has y ∧ CollapseStep a R g x y := by
  obtain ⟨b,t,k⟩ := pred_exists s
  have p := hit_plain v d (Mark.const s) (Mark.const u) (Mark.id W)
  obtain ⟨y,h,e⟩ := p.fast.sep t
  exact ⟨y,h,fun z => (e z).trans (and_iff_right_of_imp fun l => (k z).mpr l.bound)⟩

theorem collapse_equations (v : W.has a) (d : LocalRelation W R) (p : Well W a R) :
    Equations W a R (CollapseStep a R) := by
  refine ⟨v,d,p,fun _ _ _ _ _ g x y => (collapse_step v d g x y).grade _ _,?_,?_,?_⟩
  · intro g h x y _ _ _ _ l
    unfold CollapseStep Hit
    exact forall_congr' fun z => iff_congr Iff.rfl (exists_congr fun w =>
      and_congr_right fun m => and_congr_right fun r => l w m r z)
  · exact fun _ _ _ _ _ _ _ _ h k => extensional fun _ => (h _).trans (k _).symm
  exact fun _ _ m _ h _ => collapse_exists v d m (Scope.down v h)

#print axioms collapse_equations
end GapStudy.ThreeSort.Local.Obj
