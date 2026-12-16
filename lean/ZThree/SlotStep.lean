import ZThree.SlotCosts

/-! One more endpoint slot adds one block. At cutoff n+2, the
open positive checks already have existential cost at most n+1.
A single whole counterexample uses their same block. Negating
the counterexample gives universal cost n+1 for the next cell. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock Terms
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {φ : Query} {H : Gauge W K P G} {C : Spec H}
    {X : Type} {τ : Input D X} {x y z : X → Obj D} {n r : ℕ}
    {F : Matrix D}

def Reject (B : ErrorName C φ (tag D n)) (F : Matrix D) (d p t : Obj D) :=
  Timed (tag D n) t ∧ ∃ q, mem q P ∧ Sub p q ∧ B.value (d,t) q ∧ Pays F n t q

def NextCell (L : GateName C φ (tag D n)) (B : ErrorName C φ (tag D n)) (F : Matrix D) :
    Cell D := fun d p => L.value d p ∧ ¬∃ t, W.has t ∧ Reject B F d p t

theorem reject_cost (B : ErrorName C φ (tag D (n+2))) (k : Budget W F (n+2))
    (s : Schemas W (n+1)) (a : Mark W τ x) (d : Mark W τ y) (t : Mark W τ z) :
    Grade W false (n+1) τ (fun u => Reject B F (x u) (y u) (z u)) := by
  have h := s.rules (n+1) le_rfl
  have w := H.numbers
  have c (j) (l : j<n+2) : Price W (n+1) (F j) :=
    Grade.weaken (k _ l) (by omega)
  refine h.both ((timed_plain (Mark.const (Scope.down w.omega (tag_mem D (n+2)))) t).grade _ _)
    (h.existsPart false (Mark.const H.force.has) ?_)
  intro Y υ π m q b
  exact h.both ((sub_plain (m.pull d) b).grade _ _)
    (h.both ((B.double (m.pull a) (m.pull t) b false).weaken (by omega))
      (all_price h w (m.pull t) b c))

theorem step_universal (L : GateName C φ (tag D (n+2)))
    (B : ErrorName C φ (tag D (n+2))) (k : Budget W F (n+2)) (s : Schemas W (n+1)) :
    Grade W true (n+1) (extra (OneArg D)) (fun z => NextCell L B F z.1 z.2) := by
  have d := s.rules (n+1) le_rfl
  have q : Grade W false (n+1) (extra (OneArg D)) (fun z =>
      ∃ t, W.has t ∧ Reject B F z.1 z.2 t) := by
    refine (s.rules n (by omega)).exObj ?_
    intro Y υ π m t p
    exact reject_cost B k s (m.pull (Mark.id _).fst) (m.pull (Mark.snd _ _)) p
  exact d.both ((L.price true).weaken (by omega)) q.neg

theorem next_price (L : GateName C φ (tag D (n+2)))
    (B : ErrorName C φ (tag D (n+2))) (k : Budget W F (n+2)) (s : Schemas W (n+1)) :
    Price W (n+2) (NextCell L B F) :=
  (step_universal L B k s).turn

#print axioms step_universal
#print axioms next_price
end GapStudy.ThreeSort.Local.Obj.Lab
