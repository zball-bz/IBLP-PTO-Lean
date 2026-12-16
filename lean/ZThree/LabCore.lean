import ZThree.LabAtoms

/-! Finite records and calls to strictly lower endpoints. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X : Type} {τ : Input D X}
    {H : Gauge W K P G} {x y z : X → Obj D}

theorem Datum.pair (t : Datum H τ x) (u : Datum H τ y) :
    Datum H τ (fun z => Obj.pair (x z) (y z)) := by
  refine ⟨fun _ h => Scope.pair (t.owned _ h) (u.owned _ h),
    fun l k _ m => in_pair l (t.bound l k _ m) (u.bound l k _ m),?_,
    fun m => (t.read m).pair (u.read m)⟩
  exact ((Datum.snd H τ).ternary (F:=fun z x y => z=Obj.pair x y) t.fst u.fst
    fun a b c => (Plain.pair a b c).delta _).congr fun _ _ => eq_comm

theorem Datum.lower (a : Datum H τ x) (i : Datum H τ y) (m : Datum H τ z) :
    Statement H τ (fun v φ _ u => v.marking (G:=G) φ (x u) (y u) (z u)) := by
  refine ⟨?_,fun _ _ _ _ _ _ _ => Iff.rfl,
    fun s _ e => s.interior (a.read e) (i.read e) (m.read e)⟩
  intro φ
  refine a.fst.name (Q:=fun v (u : X × Obj D) j =>
    v.marking (G:=G) φ j (y u.1) (z u.1)) ?_
  refine i.fst.fst.name (Q:=fun v (u : (X × Obj D) × Obj D) j =>
    v.marking (G:=G) φ u.2 j (z u.1.1)) ?_
  refine m.fst.fst.fst.name (Q:=fun v (u : ((X × Obj D) × Obj D) × Obj D) j =>
    v.marking (G:=G) φ u.1.2 u.2 j) ?_
  refine fun _ => ⟨fun z => Clock.Gamma W K P G φ z.1.1.2 z.1.2 z.2,
    Clock.gamma_delta H φ (Mark.snd _ _).fst.fst.fst
      (Mark.snd _ _).fst.fst (Mark.snd _ _).fst (Mark.snd _ _),?_⟩
  exact fun _ h => ⟨(Clock.gamma_regular H φ h.left.left.right _ _).keep,fun _ => Iff.rfl⟩

theorem Datum.here (a : Datum H τ x) : Ground H τ (fun z => Here (x z)) := a.mem Datum.omega
theorem Datum.neq (t : Datum H τ x) (u : Datum H τ y) :
    Ground H τ (fun z => x z ≠ y z) := (t.eq u).neg

theorem Ground.top (H : Gauge W K P G) (τ : Input D X) : Ground H τ (fun _ => True) :=
  Ground.cast (Datum.eq Datum.top Datum.top) fun _ _ => by simp

theorem Ground.bottom (H : Gauge W K P G) (τ : Input D X) : Ground H τ (fun _ => False) :=
  Ground.cast (Ground.top H τ).neg fun _ _ => by simp

#print axioms Datum.lower
#print axioms Datum.pair
end GapStudy.ThreeSort.Local.Obj.Lab
