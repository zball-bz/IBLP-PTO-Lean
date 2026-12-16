import ZThree.EventRead

/-! Reading a bounded statement at a fixed position. The same
ground regular predicate can be used at every such position
containing the finite list of parameters. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G b i x t : Obj D} {φ : Query} {H : Gauge W K P G}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {R : Check W K P X}

abbrev InstanceAt (W : Scope D) (K : Space D) (P : Obj D) (X : Type) :=
  Generic W K P → Obj D → X → Prop

structure OpenName (H : Gauge W K P G) (τ : Input D X) (Q : InstanceAt W K P X) where
  value : X → Obj D → Prop
  price : Delta W 1 (extra τ) (fun z => value z.1 z.2)
  regular : ∀ x, Active W τ x → Regular P (value x)
  read : ∀ ⦃A⦄, W.has (ordinal A) → FixedPos W K (ordinal A) →
    ∀ x, WithinSet (level A) τ x → ∀ v, v.TrueAt (value x) ↔ Q v (ordinal A) x

theorem Statement.publish (e : Statement H τ R) (φ : Query) (m : Subst W υ τ π)
    (u : ∀ ⦃A⦄, FixedPos W K (ordinal A) → ∀ y, WithinSet (level A) υ y →
      WithinSet (level A) τ (π y)) :
    Nonempty (OpenName H υ (fun v b y => R v φ b (π y))) := by
  obtain ⟨F,d,t⟩ := ((e.name φ).comp (m.bind (Mark.const H.numbers.zero))).regular H.force
  refine ⟨⟨F,d,fun _ a => (t _ a).1,?_⟩⟩
  intro A h k y j v
  exact ((t _ (j.active (Scope.lower_level h))).2 v).trans (e.same v φ h k _ (u k y j)).symm

theorem visible_num (H : Gauge W K P G) (k : FixedPos W K (ordinal A))
    (m : Here i) : mem i (level A) := by
  have a := (mem_ordinal _ _).mp (k.allowed H.force.data.toWorking).2
  exact (mem_level _ _).mpr (a.1.down m)

theorem single_price {Q : Engine.Effect W K P}
    (s : Statement H (extra (OneArg D)) (fun v φ b z => Q v φ b z.1 z.2))
    (φ : Query) (m : Here i) :
    Nonempty (OpenName H (OneArg D) (fun v b d => Q v φ b i d)) := by
  refine s.publish φ ((Subst.one (Mark.const (Scope.down H.numbers.omega m))).bind (Mark.id _)) ?_
  intro A k y t
  exact (WithinSet.one (visible_num H k m)).bind (t _ rfl)

theorem double_price {Q : Engine.Test W K P}
    (s : Statement H (Triple D) (fun v φ b z => Q v φ b z.1.1 z.1.2 z.2))
    (φ : Query) (m : Here i) :
    Nonempty (OpenName H (extra (OneArg D)) (fun v b z => Q v φ b i z.1 z.2)) := by
  refine s.publish φ (((Subst.one (Mark.const (Scope.down H.numbers.omega m))).bind
    ((Mark.id _).fst)).bind (Mark.snd _ _)) ?_
  intro A k y t
  exact ((WithinSet.one (visible_num H k m)).bind (t.fst _ rfl)).bind t.snd

theorem OpenName.single {Q : InstanceAt W K P (Obj D)} (F : OpenName H (OneArg D) Q)
    {f g : X → Obj D} (a : Mark W τ f) (p : Mark W τ g) :
    Delta W 1 τ (fun z => F.value (f z) (g z)) :=
  F.price.comp ((Subst.one a).bind p)

theorem OpenName.double {Q : InstanceAt W K P (Obj D × Obj D)}
    (F : OpenName H (extra (OneArg D)) Q)
    {f g p : X → Obj D} (a : Mark W τ f) (b : Mark W τ g) (m : Mark W τ p) :
    Delta W 1 τ (fun z => F.value (f z,g z) (p z)) :=
  F.price.comp (((Subst.one a).bind b).bind m)

#print axioms single_price
#print axioms double_price
end GapStudy.ThreeSort.Local.Obj.Lab
