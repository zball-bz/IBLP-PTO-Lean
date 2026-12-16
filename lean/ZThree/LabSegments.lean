import ZThree.LabGraphs

/-! Uniform tests for all domain, order, and protection clauses
of a partial relay. Universal assertions about graph entries are
bounded by the graph itself. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

open Branch
variable {u w g : Obj D}
    {Q : Generic W K P → Query → Obj D → X → Obj D → Obj D → Prop}

def EveryEntry (g : Obj D) (F : Obj D → Obj D → Prop) :=
  ∀ i, before i g → ∀ j, before j g → At g i j → F i j

theorem entry_iff {F : Obj D → Obj D → Prop} :
    EveryEntry g F ↔ ∀ ⦃i j⦄, At g i j → F i j :=
  ⟨fun h _ _ q => h _ q.bounds.1 _ q.bounds.2 q,fun h _ _ _ _ q => h q⟩

theorem cert_AllBelow (h : Datum H τ x) (k : Datum H τ y) :
    Ground H τ (fun z => AllBelow (x z) (y z)) := by
  have d : Ground H τ (fun z => ∀ i, before i (x z) →
      ∃ j, before j (y z) ∧ At (y z) i j) := by lab_form
  exact Ground.cast d fun _ _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun _ => and_iff_right_of_imp fun q => q.bounds.2

theorem segment_iff (u g : Obj D) :
    Segment u g ↔ Bare g ∧ EveryEntry g (fun i j =>
      before i u ∧ AllBelow i g ∧ (Ordinal i → Ordinal j) ∧
      EveryEntry g (fun x y => (i=x → j=y) ∧ (before i x → before j y))) := by
  constructor
  · intro d
    refine ⟨d.bare,entry_iff.mpr fun i j k =>
      ⟨d.dom k,d.prev k,fun o => d.ordinal k o,entry_iff.mpr ?_⟩⟩
    intro x y p
    exact ⟨fun e => d.unique (e ▸ k) p,d.strict k p⟩
  rintro ⟨b,e⟩
  have f := entry_iff.mp e
  exact ⟨b,fun _ _ k => (f k).1,fun _ _ _ k l =>
    (entry_iff.mp (f k).2.2.2 l).1 rfl,fun _ _ k => (f k).2.1,
    fun _ _ _ _ k l => (entry_iff.mp (f k).2.2.2 l).2,
    fun _ _ k => (f k).2.2.1⟩

theorem cert_Segment (h : Datum H τ x) (k : Datum H τ y) :
    Ground H τ (fun z => Segment (x z) (y z)) := by
  simp only [segment_iff,EveryEntry]
  lab_form

theorem cert_Total (h : Datum H τ x) (k : Datum H τ y) :
    Ground H τ (fun z => Total (x z) (y z)) :=
  Ground.cast ((cert_Segment h k).and (cert_AllBelow h k)) fun _ _ =>
    ⟨fun d => ⟨d.1,d.2⟩,fun d => ⟨d.toSegment,d.all⟩⟩

theorem pass_iff {v : Generic W K P} {a : Obj D} :
    Pass v a u w g ↔ Segment a g ∧ At g u w ∧ EveryEntry g
      (fun x y => (u=x ∨ before u x) → v.position x →
        v.position y ∧ Held x y (trim x g)) :=
  ⟨fun d => ⟨d.toSegment,d.first,entry_iff.mpr d.protects⟩,
    fun d => ⟨d.1,d.2.1,entry_iff.mp d.2.2⟩⟩

theorem cert_Pass {f : X → Obj D} (d : Datum H τ x) (m : Datum H τ y)
    (e : Datum H τ z) (k : Datum H τ f) :
    Statement H τ (fun v _ _ r => Pass v (x r) (y r) (z r) (f r)) := by
  simp only [pass_iff,EveryEntry]
  lab_form

#print axioms cert_Pass
end GapStudy.ThreeSort.Local.Obj.Lab
