import ZThree.EventFlags

/-! All upper-endpoint calls in a trace are checked positively;
interior calls have already been compiled into the payload test.
The gate and request tests are concrete bounded statements. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Engine
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {H : Gauge W K P G}
    {Γ : Engine.Context W K P G} {s : Γ.domain → Frame W K P G}
    {t : Γ.domain → Obj D}

def Triple (D : Basis M) := extra (extra (OneArg D))

theorem seen_hit (H : Gauge W K P G) {x y : Γ.domain → Obj D} (e : Indexed Γ s)
    (m : Engine.Term Γ t) (j : Engine.Term Γ x) (a : Engine.Term Γ y) :
    Observed Γ (fun _ z => Hit (t z) (x z) (y z)) := by
  let τ := extra (extra (OneArg D))
  have k : Ground H τ (fun z => Hit z.1.1 z.1.2 z.2) :=
    hit_ground ((Datum.var (x:=id) (τ:=OneArg D) rfl).fst.fst)
      (Datum.snd H (OneArg D)).fst (Datum.snd _ _)
  have h : Readable Γ (OneArg D) t := by rintro _ rfl;exact m
  exact k.localAt e _ ((h.bind j).bind a)

theorem seen_defends (H : Gauge W K P G) (e : Indexed Γ s) (m : Engine.Term Γ t) :
    Observed Γ (fun v z =>
      Defends v G (s z).stamp (ordinal (s z).stage) (s z).slot (t z)) := by
  unfold Defends
  let R := fun (v : Generic W K P) z j x => Hit (t z) j x →
    mem j (s z).slot ∧ v.marking (G:=G) (s z).stamp (ordinal (s z).stage) j x
  have l : Observed Γ (fun v z => ∀ j, before j (t z) →
      ∀ x, before x (t z) → R v z j x) := by
    have k : Observed Γ (fun v z => ∀ j, Inside (Γ.site z).stage j → before j (t z) →
        ∀ x, Inside (Γ.site z).stage x → before x (t z) → R v z j x) := by
      refine Observed.all ?_
      intro Δ π g j a
      refine (a.term.before (m.comp g)).seen.imp ?_
      have v : Observed Δ (fun v z => ∀ x, Inside (Δ.site z).stage x →
          before x (t (π z)) → R v (π z) (j z) x) := by
        refine Observed.all ?_
        intro Θ ρ n x b
        let f := g.trans n
        exact (b.term.before (m.comp f)).seen.imp
          ((seen_hit (H:=H) (e.comp f) (m.comp f) (n.mark a).term b.term).imp
            ((e.comp f).earlier (n.mark a).term b.term))
      exact v.congr fun _ _ => by rw [g.same]
    exact k.congr fun _ _ => ⟨fun h _ b _ c =>
      h _ ((m.inside _).before b) b _ ((m.inside _).before c) c,
      fun h _ _ b _ _ c => h _ b _ c⟩
  exact l

structure Spec (H : Gauge W K P G) where
  legal : Effect W K P
  fault : Engine.Test W K P
  request : Engine.Test W K P
  legalStmt : Statement H (extra (OneArg D)) (fun v φ b z => legal v φ b z.1 z.2)
  faultStmt : Statement H (Triple D) (fun v φ b z => fault v φ b z.1.1 z.1.2 z.2)
  requestStmt : Statement H (Triple D) (fun v φ b z => request v φ b z.1.1 z.1.2 z.2)

namespace Spec
variable (C : Spec H)

def row (C : Spec H) : Effect W K P :=
  fun v φ b i d => C.legal v φ b i d ∧ ¬∃ t, before t b ∧
    C.fault v φ b i d t ∧ Defends v G φ b i t

theorem program : ∃ φ, Implements G φ C.row := by
  refine implement H ?_
  intro Γ s e k x l
  have h : Readable Γ (OneArg D) (fun z => (s z).slot) := by rintro _ rfl;exact k.term
  have j := h.bind l.term
  refine (C.legalStmt.localAt e _ j).and (Observed.neg ?_)
  let Q := fun (v : Generic W K P) z t => C.fault v (s z).stamp
    (ordinal (s z).stage) (s z).slot (x z) t ∧
      Defends v G (s z).stamp (ordinal (s z).stage) (s z).slot t
  refine (Observed.ex (R:=Q) ?_).congr ?_
  · intro Δ π m y t
    exact (C.faultStmt.localAt (e.comp m) _ ((j.comp m).bind t.term)).and
      (seen_defends H (e.comp m) t.term)
  exact fun _ _ => exists_congr fun _ => and_congr (by rw [e,before_ordinal]) Iff.rfl

theorem asking : ∃ ψ, Tests G ψ C.request := by
  refine Engine.test H ?_
  intro Γ s e k x y a b
  have h : Readable Γ (OneArg D) (fun z => (s z).slot) := by rintro _ rfl;exact k.term
  exact C.requestStmt.localAt e _ ((h.bind a.term).bind b.term)

end Spec
#print axioms Spec.program
#print axioms Spec.asking
end GapStudy.ThreeSort.Local.Obj.Lab
