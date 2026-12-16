import ZThree.SignalCost

/-! Forcing for a fixed query at a variable endpoint is Delta-one.
The two quantifiers in the regular-open existential range only
over the supplied condition set and the set of stage elements.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {X : Type} {τ : Input D X} {g a b i p : X → Obj D}
    {σ : X → ℕ → Obj D} {R : X → Obj D → Prop} {r : ℕ}

theorem Delta.allPart (s : Rules W r) (c : Bool) (a : Mark W τ i)
    (q : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Delta W r υ (fun w => R (π w) (y w))) :
    Delta W r τ (fun w => ∀ y, Part c y (i w) → R w y) :=
  fun b => s.forallPart c a fun _ m _ t => q _ m _ t b

theorem Delta.exPart (s : Rules W r) (c : Bool) (a : Mark W τ i)
    (q : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Subst W υ τ π →
      ∀ y, Mark W υ y → Delta W r υ (fun w => R (π w) (y w))) :
    Delta W r τ (fun w => ∃ y, Part c y (i w) ∧ R w y) :=
  fun b => s.existsPart c a fun _ m _ t => q _ m _ t b

omit [OrderedBasis D] in
theorem Marked.subst (h : Marked W τ σ) {Y : Type} {υ : Input D Y} {π : Y → X}
    (m : Subst W υ τ π) : Marked W υ (σ ∘ π) := fun _ => m.pull (h _)

theorem Gauge.force_delta (H : Gauge W K P G) (d : Mark W τ g) (t : Mark W τ b)
    (v : Mark W τ i) (u : Mark W τ a) (m : Mark W τ p)
    (h : Marked W τ σ) (φ : Query) : Delta W 1 τ (fun z =>
      Query.Force P (a z) (Clock.Signals W K G (g z) (b z) (i z)) (σ z) (p z) φ) := by
  let s := H.rules
  induction φ generalizing X with
  | eq j k => exact (Plain.eq (h j) (h k)).delta _
  | mem j k => exact (Plain.mem (h j) (h k)).delta _
  | order j k => exact (Plain.before (h j) (h k)).delta _
  | relation n j k => exact H.signal_delta n d t v (h j) (h k) m
  | and _ _ ih jh => exact (ih d t v u m h).and s (jh d t v u m h)
  | neg _ ih =>
    unfold Query.Force Deny
    refine Delta.neg (Delta.exPart s false (Mark.const H.force.has) ?_)
    intro Y υ π n y k
    exact ((sub_plain (n.pull m) k).delta _).and s
      (ih (n.pull d) (n.pull t) (n.pull v) (n.pull u) k (h.subst n))
  | ex j _ ih =>
    unfold Query.Force Positive
    refine Delta.allPart s false (Mark.const H.force.has) ?_
    intro Y υ π n y k
    refine ((sub_plain (n.pull m) k).delta _).imp s
      (Delta.exPart s false (Mark.const H.force.has) ?_)
    intro Z κ ρ l z r
    let e := n.trans l
    refine ((sub_plain (l.pull k) r).delta _).and s
      (Delta.exPart s false (e.pull u) ?_)
    intro I ξ δ c x q
    let f := e.trans c
    exact ih (f.pull d) (f.pull t) (f.pull v) (f.pull u) (c.pull r)
      ((h.subst f).updateValue j q)

#print axioms Gauge.force_delta
end GapStudy.ThreeSort.Local.Obj
