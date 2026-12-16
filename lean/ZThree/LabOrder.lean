import ZThree.LabChecker

/-! The ordinal and level tests, the canonical order, and local
enumeration. Each definition uses actual bounded quantifiers. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

open Branch
variable {u w : Obj D}

theorem cert_Trans (p : Datum H τ x) : Ground H τ (fun z => Trans (x z)) := by
  change Ground H τ (fun z => ∀ v, mem v (x z) → ∀ u, mem u v → mem u (x z))
  lab_form

theorem cert_Ordinal (p : Datum H τ x) : Ground H τ (fun z => Ordinal (x z)) := by
  change Ground H τ (fun z => Trans (x z) ∧ ∀ v, mem v (x z) → Trans v)
  lab_form

theorem cert_LimitOrdinal (p : Datum H τ x) :
    Ground H τ (fun z => LimitOrdinal (x z)) := by
  have h : Ground H τ (fun z => Ordinal (x z) ∧ (∃ y, mem y (x z) ∧ True) ∧
      ∀ y, mem y (x z) → ∃ w, mem w (x z) ∧ mem y w) := by lab_form
  exact Ground.cast h fun _ _ => by simp only [LimitOrdinal,and_true]

theorem cert_Admits (p : Datum H τ x) :
    Ground H τ (fun z => Admits (x z)) := by
  unfold Admits
  lab_form

theorem cert_lowerSet (p : Datum H τ x) : Datum H τ (fun z => lowerSet (x z)) := by
  refine Datum.from_graph (fun _ l => lower_owned (p.owned _ l))
    (fun {S} l h z a => lower_owned (W:=.atLimit S l) (p.bound l h z a)) ?_
  have h : Rigid H (extra τ) (fun z =>
      (∀ y, mem y z.2 → before y (x z.1)) ∧ ∀ y, before y (x z.1) → mem y z.2) := by
    lab_form
  refine h.congr ?_
  intro z
  constructor
  · rintro ⟨r,s⟩
    exact extensional fun _ => (lower_iff _ _).trans ⟨s _,r _⟩
  intro e
  rw [←e]
  exact ⟨fun _ => (lower_iff _ _).mp,fun _ => (lower_iff _ _).mpr⟩

theorem cert_getN (p : Datum H τ x) (a : Numeric H τ b) :
    Datum H τ (fun z => getN (x z) (b z)) := p.fetch a

theorem cert_Sub (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => Sub (x z) (y z)) := by
  change Ground H τ (fun z => ∀ v, mem v (x z) → mem v (y z))
  lab_form

theorem cert_Surjects (p : Datum H τ x) (q : Datum H τ y) (m : Datum H τ z) :
    Ground H τ (fun u => Surjects (x u) (y u) (z u)) := by
  unfold Surjects MapOn Typed Functional Onto
  lab_form

theorem cert_ListedAt (p : Datum H τ x) (q : Datum H τ y) :
    Ground H τ (fun z => ListedAt (x z) (y z)) := by
  unfold ListedAt
  lab_form

#print axioms cert_Ordinal
#print axioms cert_ListedAt
end GapStudy.ThreeSort.Local.Obj.Lab
