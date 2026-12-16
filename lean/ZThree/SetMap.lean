import ZThree.CollapseRule

/-! A function on a represented set is used only together with a
graph realizing its complete restriction to that set. Values at
other arguments are irrelevant. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c x y g : Obj D} {R : Obj D → Obj D → Prop}
    {f : Obj D → Obj D} {r : ℕ}

def SetMap (W : Scope D) (a : Obj D) (f : Obj D → Obj D) :=
  ∃ g, W.has g ∧ ∀ x y, At g x y ↔ mem x a ∧ f x=y

def Collapses (a : Obj D) (R : Obj D → Obj D → Prop) (f : Obj D → Obj D) :=
  ∀ x, mem x a → ∀ z, mem z (f x) ↔ ∃ y, mem y a ∧ R y x ∧ f y=z

def RangeOf (f : Obj D → Obj D) (a b : Obj D) :=
  ∀ z, mem z b ↔ ∃ x, mem x a ∧ f x=z

theorem realize_map (h : W.has g) (d : ∀ x, mem x a → HasRow g x)
    (e : ∀ x y, At g x y → mem x a)
    (u : ∀ x y z, At g x y → At g x z → y=z) :
    ∃ f, SetMap W a f ∧ ∀ x y, At g x y ↔ mem x a ∧ f x=y := by
  classical
  let f := fun x => if p : mem x a then (d x p).choose else g
  have l (x y) : At g x y ↔ mem x a ∧ f x=y := by
    constructor
    · intro k
      have m := e x y k
      exact ⟨m,by rw [show f x=(d x m).choose from dif_pos m];exact u _ _ _ (d x m).choose_spec.2 k⟩
    rintro ⟨m,rfl⟩
    rw [show f x=(d x m).choose from dif_pos m]
    exact (d x m).choose_spec.2
  exact ⟨f,⟨g,h,l⟩,l⟩

theorem SetMap.output (h : SetMap W a f) (p : mem x a) : W.has (f x) := by
  obtain ⟨g,t,e⟩ := h
  exact ((e _ _).mpr ⟨p,rfl⟩).right t

theorem SetMap.range (h : SetMap W a f) (u : W.has a) :
    ∃ b, W.has b ∧ RangeOf f a b := by
  obtain ⟨g,t,e⟩ := h
  obtain ⟨c,k,r⟩ := pred_exists t
  have p : Predicate W (fun y => ∃ x, mem x a ∧ At g x y) := by
    intro X τ y v
    refine exMember (Mark.const u) ?_
    intro Y υ π m x j
    exact (Mark.const t).entry j (m.mark v)
  obtain ⟨b,l,s⟩ := p.sep k
  refine ⟨b,l,fun z => (s _).trans ⟨?_,?_⟩⟩
  · exact fun ⟨_,x,d,h⟩ => ⟨_,d,((e _ _).mp h).2⟩
  rintro ⟨x,m,rfl⟩
  have v := (e _ _).mpr ⟨m,rfl⟩
  exact ⟨(r _).mpr v.bounds.2,x,m,v⟩

theorem SetMap.range_covered (h : SetMap W a f) (d : RangeOf f a b)
    (u : W.has c) (p : W.has a) (q : W.has b) (v : Covers W c a) :
    Covers W c b := by
  obtain ⟨g,t,e⟩ := h
  refine CoveredOfImage (R:=At g) (fun x y => (Mark.const t).entry x y) u p q v ?_ ?_
  · intro y m
    obtain ⟨x,k,rfl⟩ := (d _).mp m
    exact ⟨x,k,(e _ _).mpr ⟨k,rfl⟩⟩
  exact fun _ _ _ _ _ _ l r => ((e _ _).mp l).2.symm.trans ((e _ _).mp r).2

theorem collapse (s : Schemas W (r+1)) (u : W.has a)
    (d : LocalRelation W R) (w : Well W a R) :
    ∃ f, SetMap W a f ∧ Collapses a R f := by
  have t := collapse_equations u d w
  obtain ⟨g,v,h,k⟩ := t.solve s
  obtain ⟨f,p,e⟩ := realize_map v k (fun _ _ l => (h.read l).1)
    (fun _ _ _ m n => t.agree v v h h m n)
  refine ⟨f,p,?_⟩
  intro x m z
  have q := (h.read ((e _ _).mpr ⟨m,rfl⟩)).2.2
  exact (q z).trans (exists_congr fun y => and_congr_right fun l =>
    and_congr Iff.rfl ((e _ _).trans (and_iff_right l)))

omit [Adequate D] in
theorem Collapses.image (h : Collapses a R f) (p : mem x a) (q : mem y a) (k : R x y) :
    mem (f x) (f y) := (h _ q _).mpr ⟨_,p,k,rfl⟩

#print axioms SetMap.range
#print axioms collapse
end GapStudy.ThreeSort.Local.Obj
