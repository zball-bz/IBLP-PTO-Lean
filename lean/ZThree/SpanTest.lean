import ZThree.SpanStep

/-! A bounded discrepancy test for the internal rank induction.
Both endpoints and the two tables are supplied as objects. The
actual height map at the extra top point is included explicitly.
-/
namespace GapStudy.ThreeSort.Local.Obj.Span
open Space Function Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G a p b x y i J k : Obj D} {φ : Query}
    (U : Span W K A P G φ)

def LevelKey (U : Span W K A P G φ) (J b y : Obj D) :=
  (b=ordinal U.B ∧ y=ordinal A) ∨ At J b y

def CompareAt (U : Span W K A P G φ) (J b i : Obj D) :=
  ∀ v, mem v (adj (level A) (ordinal A)) → U.LevelKey J b v →
    ∀ x, mem x (level U.B) → ∀ y, before y J → At J x y →
      ∀ p, mem p P → Sub U.r p →
        (Read U.small (pair b i) x p ↔ Read U.big (pair v i) y U.r)

def Check (U : Span W K A P G φ) (k : Obj D) :=
  ∀ b, before b k → ∀ i, before i k → k=pair b i → U.SameRow b i

def CompareCode (U : Span W K A P G φ) (J k : Obj D) :=
  ∀ b, before b k → ∀ i, before i k → k=pair b i → U.CompareAt J b i

theorem key_iff (e : ∀ x y, At J x y ↔ mem x (level U.B) ∧ U.j x=y)
    (u : U.Below b) : U.LevelKey J b y ↔ U.up b=y := by
  unfold LevelKey
  rw [e]
  rcases u with d|rfl
  · rw [U.at_old d,and_iff_right (show mem b (level U.B) from
      (mem_level _ _).mpr ((mem_ordinal _ _).mp d).1)]
    exact or_iff_right fun h => no_self _ (h.1 ▸ d)
  rw [U.at_top]
  have l : ¬mem (ordinal U.B) (level U.B) := fun h => ordinal_out _ ((mem_level _ _).mp h)
  simp only [l,false_and,or_false,true_and]
  exact eq_comm

theorem compare_iff (e : ∀ x y, At J x y ↔ mem x (level U.B) ∧ U.j x=y)
    (u : U.Below b) : U.CompareAt J b i ↔ U.SameRow b i := by
  constructor
  · intro t x h p l
    have v : mem (U.up b) (adj (level A) (ordinal A)) :=
      (mem_adj _ _ _).mpr ((U.upper_lt u).imp_left
        fun w => (mem_level _ _).mpr ((mem_ordinal _ _).mp w).1)
    have y := (mem_level _ _).mpr h
    have z := (e _ _).mpr ⟨y,rfl⟩
    exact t _ v ((U.key_iff e u).mpr rfl) _ y _ z.bounds.2 z _ l.1 l.2
  intro t v _ q x h y _ k p m l
  obtain rfl := (U.key_iff e u).mp q
  obtain rfl := ((e _ _).mp k).2
  exact t _ ((mem_level _ _).mp h) _ ⟨m,l⟩

theorem compare_test (h : W.has J) :
    LocalRelation W (U.CompareAt J) := by
  intro X τ b i m f
  have bound := Scope.adj U.panel.area U.panel.upper
  have ru := U.force.owned U.top_valid
  refine Plain.forallPart false (Mark.const bound) ?_
  intro Y υ π n v t
  have a := n.pull m
  have r := ((Plain.eq a (Mark.const U.matchUp.upper)).and
    (Plain.eq t (Mark.const U.panel.upper))).or (Plain.entry (Mark.const h) a t)
  refine r.imp (Plain.forallPart false (Mark.const (Scope.lower_level U.matchUp.upper)) ?_)
  intro Z κ ρ l x q
  refine Plain.forallPart true (Mark.const h) ?_
  intro L ξ σ w y u
  refine (Plain.entry (Mark.const h) (w.pull q) u).imp
    (Plain.forallPart false (Mark.const U.force.has) ?_)
  intro T ζ δ g p k
  let c := w.trans g
  let e := l.trans c
  have j := (n.trans e).pull f
  exact (sub_plain (Mark.const ru) k).imp
    ((access_plain (Mark.const U.smallStored) (e.pull a) j (c.pull q) k).iff
      (access_plain (Mark.const U.panel.stored) (e.pull t) j (g.pull u) (Mark.const ru)))

theorem comparison_slice : Slice W (Clock (ordinal U.B)) U.Check := by
  obtain ⟨J,l,e⟩ := U.inv.graph
  have d : Predicate W (U.CompareCode J) := by
    intro X τ k h
    refine allEarlier h ?_
    intro Y υ π m b t
    refine allEarlier (m.mark h) ?_
    intro Z ξ ρ n i v
    exact (((m.trans n).mark h).pair (n.mark t) v).imp ((U.compare_test l).link (n.mark t) v)
  have q := U.matchUp.upper
  refine (d.sep (Scope.product (Scope.adj q q) U.gauge.numbers.omega)).congr ?_
  intro z m
  refine forall_congr' fun b => imp_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun _ => imp_congr_right fun a => ?_
  subst z
  exact U.compare_iff e (mem_clock.mp m).1

#print axioms comparison_slice
end GapStudy.ThreeSort.Local.Obj.Span
