import ZThree.LabPanel

/-! Deterministic ground tests. In addition to their block count
they admit static patterns on all assigned stages. This is the
class used for definable data operations and record selectors. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

variable {Q R : X → Prop} {F : X → Obj D → Prop}

structure Rigid (H : Gauge W K P G) (τ : Input D X) (Q : X → Prop) : Prop where
  price : Delta W 1 τ Q
  read : ∀ {Γ : Engine.Context W K P G} {ρ : Γ.domain → X}, Readable Γ τ ρ →
    Engine.Static Γ (Q ∘ ρ)

namespace Rigid
theorem ground (h : Rigid H τ Q) : Ground H τ Q := Lab.ground h.price h.read

theorem comp {π : Y → X} (h : Rigid H τ Q) (m : Route υ τ π) : Rigid H υ (Q ∘ π) :=
  ⟨h.price.comp (m.subst W),fun {_} {ρ} r => h.read (ρ:=π ∘ ρ) fun _ e => r _ (m e)⟩

theorem fst (h : Rigid H τ Q) : Rigid H (extra τ) (fun z => Q z.1) :=
  h.comp (Route.fst _)

theorem congr (h : Rigid H τ Q) (e : ∀ z, Q z ↔ R z) : Rigid H τ R :=
  ⟨h.price.congr (fun _ _ => e _),fun m => Engine.Static.congr (h.read m) fun _ => e _⟩

theorem and (h : Rigid H τ Q) (k : Rigid H τ R) : Rigid H τ (fun u => Q u ∧ R u) :=
  ⟨h.price.and H.rules k.price,fun m => (h.read m).and (k.read m)⟩

theorem or (h : Rigid H τ Q) (k : Rigid H τ R) : Rigid H τ (fun u => Q u ∨ R u) :=
  ⟨h.price.or H.rules k.price,fun m => (h.read m).or (k.read m)⟩

theorem neg (h : Rigid H τ Q) : Rigid H τ (fun u => ¬Q u) :=
  ⟨h.price.neg,fun m => (h.read m).neg⟩

theorem imp (h : Rigid H τ Q) (k : Rigid H τ R) : Rigid H τ (fun u => Q u → R u) :=
  ⟨h.price.imp H.rules k.price,fun m => (h.read m).arr (k.read m)⟩

theorem iff (h : Rigid H τ Q) (k : Rigid H τ R) : Rigid H τ (fun u => Q u ↔ R u) :=
  ⟨h.price.iff H.rules k.price,fun m => (h.read m).iff (k.read m)⟩

theorem eq (p : Datum H τ x) (q : Datum H τ y) : Rigid H τ (fun u => x u=y u) :=
  ⟨p.binary (F:=Eq) q fun m e => (Plain.eq m e).delta _,fun m => (p.read m).eq (q.read m)⟩

theorem mem (p : Datum H τ x) (q : Datum H τ y) : Rigid H τ (fun u => Obj.mem (x u) (y u)) :=
  ⟨p.binary (F:=Obj.mem) q fun m e => (Plain.mem m e).delta _,fun m => (p.read m).mem (q.read m)⟩

theorem before (p : Datum H τ x) (q : Datum H τ y) :
    Rigid H τ (fun u => Obj.before (x u) (y u)) :=
  ⟨p.binary (F:=Obj.before) q fun m e => (Plain.before m e).delta _,
    fun m => (p.read m).before (q.read m)⟩

theorem entry (p : Datum H τ x) (q : Datum H τ y) (r : Datum H τ z) :
    Rigid H τ (fun u => At (x u) (y u) (z u)) := mem (q.pair r) p

theorem some (c : Bool) (p : Datum H τ x)
    (d : Rigid H (extra τ) (fun z => F z.1 z.2)) :
    Rigid H τ (fun u => ∃ y, Part c y (x u) ∧ F u y) := by
  refine ⟨p.price (R:=fun z a => ∃ y, Part c y a ∧ F z y) ?_,?_⟩
  · refine Delta.exPart H.rules c (Mark.snd _ _) ?_
    intro Y υ π m y t
    exact d.price.comp (((Subst.fst _ _).trans m).bind t)
  intro Γ ρ m
  have t := p.read m
  refine Engine.Static.congr (Engine.Static.ex
    (Q:=fun u y => Part c y (x (ρ u)) ∧ F (ρ u) y) ?_) ?_
  · intro Δ π n y l
    have b : Engine.Static Δ (fun z => Part c (y z) (x (ρ (π z)))) := by
      cases c
      · exact l.term.mem (t.comp n)
      exact l.term.before (t.comp n)
    exact b.and (d.read ((m.comp n).bind l.term))
  exact fun _ => exists_congr fun _ =>
    and_iff_right_of_imp fun v => (t.inside _).before (part_prior v.1)

theorem all (c : Bool) (p : Datum H τ x)
    (d : Rigid H (extra τ) (fun z => F z.1 z.2)) :
    Rigid H τ (fun u => ∀ y, Part c y (x u) → F u y) :=
  (some (F:=fun u y => ¬F u y) c p d.neg).neg.congr fun _ => by simp

end Rigid
#print axioms Rigid.some
end GapStudy.ThreeSort.Local.Obj.Lab
