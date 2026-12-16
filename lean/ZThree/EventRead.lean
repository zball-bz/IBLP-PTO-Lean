import ZThree.EventEngine

/-! The generic interpretation of the whole relation of positive
calls. This gives one condition establishing all required cells,
even when the length of the relation is nonstandard. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G b i t j x : Obj D} {φ : Query}
    {X : Type} {τ : Input D X} {l u z p : X → Obj D}
    {F : Obj D → Obj D → Prop}

def Charged (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query) (b i t p : Obj D) :=
  ∀ j, before j t → ∀ x, before x t → Hit t j x →
    mem j i ∧ Gamma W K P G φ b j x p

theorem every (v : Generic W K P) (m : W.has t)
    (u : ∀ j, before j t → Regular P (F j))
    (d : ∀ {Y : Type} {υ : Input D Y} {j q}, Mark W υ j → Mark W υ q →
      Delta W 1 υ (fun z => F (j z) (q z))) :
    v.TrueAt (fun p => ∀ j, before j t → F j p) ↔ ∀ j, before j t → v.TrueAt (F j) := by
  refine v.universal ?_ u
  refine v.rules.sep (b:=false) (v.rules.existsPart true (Mark.const m) ?_) v.force.has
  intro Y υ π n y a
  change Grade W false 1 υ (fun z => ¬∃ r, mem r P ∧ Sub (π z) r ∧ F (y z) r)
  refine Grade.neg (b:=true) (v.rules.existsPart false (Mark.const v.force.has) ?_)
  intro Z κ ρ k r c
  exact v.rules.both ((sub_plain ((n.trans k).pull (Mark.id W)) c).grade _ _)
    (d (k.pull a) c true)

omit [OrderedBasis D] in
theorem conditional (P : Obj D) (A : Prop) {F : Obj D → Prop}
    (e : Regular P F) : Regular P (fun q => A → F q) := by
  refine ⟨fun _ h d _ t a => e.keep _ h (d a) _ t,?_⟩
  intro q h d a
  exact e.closed _ h fun _ m r => (d _ m r).imp fun _ k => ⟨k.1,k.2.1,k.2.2 a⟩

theorem charged_cost (H : Gauge W K P G) (φ : Query)
    (m : W.has b) (a : W.has i) (k : Mark W τ z) (q : Mark W τ p) :
    Delta W 1 τ (fun u => Charged W K P G φ b i (z u) (p u)) := by
  refine Delta.allPart H.rules true k ?_
  intro Y υ π l j d
  refine Delta.allPart H.rules true (l.pull k) ?_
  intro Z κ ρ h x t
  let w := l.trans h
  exact ((hit_plain (w.pull k) (h.pull d) t).delta _).imp H.rules
    (((Plain.mem (h.pull d) (Mark.const a)).delta _).and H.rules
      (gamma_delta H φ (Mark.const m) (h.pull d) t (w.pull q)))

theorem charged_regular (H : Gauge W K P G) (φ : Query) (m : W.has b) (i t : Obj D) :
    Regular P (Charged W K P G φ b i t) :=
  all_regular fun _ _ => all_regular fun _ _ =>
    conditional _ _ ((const_regular _ _).conj (gamma_regular H φ m _ _))

theorem charged (v : Generic W K P) (H : Gauge W K P G) (φ : Query)
    (m : W.has b) (a : W.has i) (s : W.has t) :
    v.TrueAt (Charged W K P G φ b i t) ↔ Defends v G φ b i t := by
  let F := fun j x p => Hit t j x → mem j i ∧ Gamma W K P G φ b j x p
  have k (j x) : Regular P (F j x) :=
    conditional _ _ ((const_regular _ _).conj (gamma_regular H φ m _ _))
  have d : ∀ {Y : Type} {υ : Input D Y} {j x q}, Mark W υ j → Mark W υ x →
      Mark W υ q → Delta W 1 υ (fun z => F (j z) (x z) (q z)) :=
    fun u h q => ((hit_plain (Mark.const s) u h).delta _).imp H.rules
      (((Plain.mem u (Mark.const a)).delta _).and H.rules (gamma_delta H φ (Mark.const m) u h q))
  refine (every (F:=fun j p => ∀ x, before x t → F j x p) v s
    (fun _ _ => all_regular fun _ _ => k _ _) ?_).trans ?_
  · intro Y υ j q u w
    exact Delta.allPart H.rules true (Mark.const s) fun _ l _ a => d (l.pull u) a (l.pull w)
  refine forall_congr' fun j => forall_congr' fun u => ?_
  refine (every (F:=F j) v s (fun _ _ => k _ _) (d (Mark.const (Scope.lower s u)))).trans ?_
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨_,r,c⟩ l
    exact ⟨(c l).1,_,r,(c l).2⟩
  intro e
  by_cases p : Hit t j x
  · obtain ⟨r,q,h,z⟩ := e p
    exact ⟨q,h,fun _ => ⟨r,z⟩⟩
  exact v.nonempty.imp fun _ j => ⟨j,fun h => (p h).elim⟩

#print axioms charged
end GapStudy.ThreeSort.Local.Obj.Lab
