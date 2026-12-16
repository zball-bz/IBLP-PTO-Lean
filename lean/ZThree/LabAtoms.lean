import ZThree.LabBind

/-! Ordinary ground atoms, positions, numerical tests, and calls
to a strictly interior cell. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {Q R : X → Prop}

abbrev Ground (H : Gauge W K P G) (τ : Input D X) (T : X → Prop) :=
  Statement H τ (fun _ _ _ => T)

theorem ground (q : Delta W 1 τ Q)
    (t : ∀ {Γ : Engine.Context W K P G} {ρ : Γ.domain → X}, Readable Γ τ ρ →
      Engine.Static Γ (Q ∘ ρ)) : Ground H τ Q :=
  ⟨fun _ => Named.ground (q.comp (.fst _ _)),fun _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ m => (t m).seen⟩

theorem Ground.cast (t : Ground H τ Q) (e : ∀ z, Active W τ z → (Q z ↔ R z)) :
    Ground H τ R := Statement.congr t fun _ _ _ _ z q => e z q

theorem Datum.binary {F : Obj D → Obj D → Prop} (t : Datum H τ x) (k : Datum H τ y)
    (d : ∀ {Y : Type} {υ : Input D Y} {u v}, Mark W υ u → Mark W υ v →
      Delta W 1 υ (fun w => F (u w) (v w))) : Delta W 1 τ (fun z => F (x z) (y z)) :=
  t.price (R:=fun z p => F p (y z)) (k.fst.price
    (R:=fun (z : X × Obj D) q => F z.2 q) (d (Mark.snd _ _).fst (Mark.snd _ _)))

theorem Datum.ternary {F : Obj D → Obj D → Obj D → Prop} (t : Datum H τ x)
    (k : Datum H τ y) (p : Datum H τ z)
    (d : ∀ {Y : Type} {υ : Input D Y} {u v w}, Mark W υ u → Mark W υ v → Mark W υ w →
      Delta W 1 υ (fun s => F (u s) (v s) (w s))) :
    Delta W 1 τ (fun s => F (x s) (y s) (z s)) := by
  refine t.price (R:=fun w a => F a (y w) (z w)) ?_
  refine k.fst.price (R:=fun (w : X × Obj D) b => F w.2 b (z w.1)) ?_
  refine p.fst.fst.price (R:=fun (w : (X × Obj D) × Obj D) c => F w.1.2 w.2 c) ?_
  exact d (Mark.snd _ _).fst.fst (Mark.snd _ _).fst (Mark.snd _ _)

namespace Datum

theorem eq (t : Datum H τ x) (k : Datum H τ y) : Ground H τ (fun u => x u=y u) :=
  ground (t.binary (F:=Eq) k fun a b => (Plain.eq a b).delta _)
    fun m => (t.read m).eq (k.read m)

theorem mem (t : Datum H τ x) (k : Datum H τ y) : Ground H τ (fun u => Obj.mem (x u) (y u)) :=
  ground (t.binary (F:=Obj.mem) k fun a b => (Plain.mem a b).delta _)
    fun m => (t.read m).mem (k.read m)

theorem before (t : Datum H τ x) (k : Datum H τ y) :
    Ground H τ (fun u => Obj.before (x u) (y u)) :=
  ground (t.binary (F:=Obj.before) k fun a b => (Plain.before a b).delta _)
    fun m => (t.read m).before (k.read m)

theorem entry (d : Datum H τ x) (t : Datum H τ y) (k : Datum H τ z) :
    Ground H τ (fun u => At (x u) (y u) (z u)) :=
  ground (d.ternary (F:=At) t k fun a b c => (Plain.entry a b c).delta _)
    fun m => (d.read m).entry (t.read m) (k.read m)

theorem good (d : Datum H τ x) : Ground H τ (fun u => Obj.mem (x u) G) :=
  ground (d.price (R:=fun _ a => Obj.mem a G)
    ((Plain.mem (Mark.snd _ _) (Mark.const H.ground)).delta _)) fun m => (d.read m).good

theorem selected (d : Datum H τ x) :
    Statement H τ (fun v _ _ u => v.position (x u)) := by
  refine ⟨?_,fun _ _ _ _ _ _ _ => Iff.rfl,fun _ _ m => (d.read m).selected⟩
  intro _
  refine d.fst.name (Q:=fun v _ y => v.position y) ?_
  exact fun _ => ⟨fun z => Position W K z.2,
    H.position_delta (Mark.snd _ _).fst (Mark.snd _ _),
    fun _ _ => ⟨position_keep _ _ _ _,fun _ => Iff.rfl⟩⟩

end Datum
#print axioms Datum.entry
#print axioms Datum.selected
end GapStudy.ThreeSort.Local.Obj.Lab
