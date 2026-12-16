import ZThree.GenericRegular

/-! Every abstract pattern over the concrete earlier table gives
a Delta-one name for any marked assignment. No finiteness of the
type of available variable names is needed. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X J : Type} {τ : Input D X}
    {σ : X → J → Obj D} {p : X → Obj D}

namespace Frame
variable (s : Frame W K P G)

theorem price (θ : Pattern J) (m : Obj.Mark W τ p)
    (h : ∀ i, Obj.Mark W τ (fun z => σ z i)) :
    Delta W 1 τ (fun z => s.read (σ z) (p z) θ) := by
  have d := s.gauge
  have a := Scope.lower_level s.bound
  have w := Scope.down s.gauge.numbers.omega s.number
  induction θ generalizing X with
  | eq i j => exact (Plain.eq (h i) (h j)).delta _
  | mem i j => exact (Plain.mem (h i) (h j)).delta _
  | order i j => exact (Plain.before (h i) (h j)).delta _
  | rel n i j =>
    exact d.signal_delta n (Obj.Mark.const s.present) (Obj.Mark.const s.bound)
      (Obj.Mark.const w) (h i) (h j) m
  | and _ _ ih jh => exact (ih m h).and d.rules (jh m h)
  | neg _ ih =>
    unfold Focus.read
    simp only [Pattern.eval,Deny]
    refine Delta.neg (Delta.exPart d.rules false (Obj.Mark.const d.force.has) ?_)
    intro Y υ π n y k
    exact ((sub_plain (n.pull m) k).delta _).and d.rules
      (ih (σ:=σ ∘ π) k (fun i => n.pull (h i)))
  | ex _ ih =>
    unfold Focus.read
    simp only [Pattern.eval,Positive]
    refine Delta.allPart d.rules false (Obj.Mark.const d.force.has) ?_
    intro Y υ π n y k
    refine ((sub_plain (n.pull m) k).delta _).imp d.rules
      (Delta.exPart d.rules false (Obj.Mark.const d.force.has) ?_)
    intro Z κ ρ l z r
    refine ((sub_plain (l.pull k) r).delta _).and d.rules
      (Delta.exPart d.rules false (Obj.Mark.const a) ?_)
    intro I ξ δ c x q
    let f := (n.trans l).trans c
    refine ih (σ:=fun t => Arith.adjoin (σ (π (ρ (δ t)))) (x t)) (c.pull r) ?_
    rintro (_|i)
    · exact q
    exact f.pull (h _)

theorem decides (θ : Pattern J) {η : J → Obj D} (e : ∀ i, Inside s.stage (η i)) :
    Slice W P (fun p => s.read η p θ) :=
  s.gauge.rules.sep (s.price (σ:=fun _ => η) θ (Obj.Mark.id W)
    (fun _ => Obj.Mark.const (Scope.down (Scope.lower_level s.bound)
      ((mem_level _ _).mpr (e _)))) false) s.gauge.force.has

theorem collects (θ : Pattern (Option J)) {η : J → Obj D} (e : ∀ i, Inside s.stage (η i)) :
    Slice W P (fun p => ∃ y, mem y (level s.stage) ∧
      s.read (Arith.adjoin η y) p θ) := by
  have k := Scope.lower_level s.bound
  refine s.gauge.rules.sep (b:=false) (s.gauge.rules.existsPart false
    (Obj.Mark.const k) ?_) s.gauge.force.has
  intro Y υ π m y t
  refine s.price (σ:=fun z => Arith.adjoin η (y z)) θ (m.pull (Obj.Mark.id _)) ?_ false
  rintro (_|i)
  · exact t
  exact Obj.Mark.const (Scope.down k ((mem_level _ _).mpr (e _)))

end Frame
#print axioms Frame.price
#print axioms Frame.collects
end GapStudy.ThreeSort.Local.Obj.Engine
