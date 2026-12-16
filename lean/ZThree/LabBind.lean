import ZThree.LabData

/-! Closure under all bounded quantifiers, including canonical
predecessor segments. Ordinary terms may occur at the bound. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x : X → Obj D}
    {Q : Generic W K P → Query → Obj D → X → Obj D → Prop}

theorem Datum.use (d : Datum H τ x)
    (r : Statement H (extra τ) (fun v φ b z => Q v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => Q v φ b z (x z)) := by
  refine ⟨?_,?_,fun e _ m => r.localAt e _ (m.bind (d.read m))⟩
  · intro φ
    have k := Subst.fst W (extra τ)
    have e := (Subst.fst W τ).trans k
    exact d.fst.name (Q:=fun v (z : X × Obj D) y => Q v φ z.2 z.1 y)
      ((r.name φ).comp ((e.bind (Mark.snd _ _)).bind (k.pull (Mark.snd _ _))))
  intro v φ A h p z m
  have t := p.limit H.force.data.toWorking
  have e := ordinal_lt.mp (p.allowed H.force.data.toWorking).2
  exact r.same v φ h p _ (m.bind ((mem_level _ _).mpr (d.bound t e _ m)))

theorem Statement.existsVar (c : Bool) (a : x ∈ τ)
    (r : Statement H (extra τ) (fun v φ b z => Q v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => ∃ y, Part c y (x z) ∧ Q v φ b z y) := by
  refine ⟨?_,?_,?_⟩
  · intro φ
    have k := Subst.fst W (extra τ)
    have e := (Subst.fst W τ).trans k
    exact Named.some (Q:=fun v (z : X × Obj D) y => Q v φ z.2 z.1 y)
      c (Mark.fst (.inl a)) ((r.name φ).comp ((e.bind (Mark.snd _ _)).bind
        (k.pull (Mark.snd _ _))))
  · intro v φ A h p z m
    exact exists_congr fun _ => and_congr_right fun t => r.same v φ h p _
      (m.bind ((mem_level _ _).mpr (((mem_level _ _).mp (m _ a)).before (part_prior t))))
  intro Γ s e ρ m
  refine Engine.Observed.part (R:=fun v t y => Q v (s t).stamp
    (ordinal (s t).stage) (ρ t) y) c (m _ a) ?_
  intro Δ π f y t
  exact r.localAt (e.comp f) _ ((m.comp f).bind t.term)

theorem Statement.some (c : Bool) (a : Datum H τ x)
    (r : Statement H (extra τ) (fun v φ b z => Q v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => ∃ y, Part c y (x z) ∧ Q v φ b z y) := by
  have d : Route (extra (extra τ)) (extra τ) (fun z => (z.1.1,z.2)) := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact .inl rfl
    exact Route.fst _ (Route.fst _ i.property)
  exact a.use (Q:=fun v φ b z x => ∃ y, Part c y x ∧ Q v φ b z y)
    (Statement.existsVar (Q:=fun v φ b (z : X × Obj D) y => Q v φ b z.1 y)
      c (x:=Prod.snd) (.inl rfl) (r.comp d))

theorem Statement.all (c : Bool) (a : Datum H τ x)
    (r : Statement H (extra τ) (fun v φ b z => Q v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => ∀ y, Part c y (x z) → Q v φ b z y) :=
  (Statement.some (Q:=fun v φ b z y => ¬Q v φ b z y) c a r.neg).neg.congr
    fun _ _ _ _ _ _ => by simp

theorem Statement.existsPart (c : Bool) (a : Datum H τ x)
    (r : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Datum H υ y → Statement H υ (fun v φ b z => Q v φ b (π z) (y z))) :
    Statement H τ (fun v φ b z => ∃ y, Part c y (x z) ∧ Q v φ b z y) :=
  Statement.some c a (r _ (Route.fst _) _ (Datum.snd _ _))

theorem Statement.forallPart (c : Bool) (a : Datum H τ x)
    (r : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Datum H υ y → Statement H υ (fun v φ b z => Q v φ b (π z) (y z))) :
    Statement H τ (fun v φ b z => ∀ y, Part c y (x z) → Q v φ b z y) :=
  Statement.all c a (r _ (Route.fst _) _ (Datum.snd _ _))

#print axioms Datum.use
#print axioms Statement.some
end GapStudy.ThreeSort.Local.Obj.Lab
