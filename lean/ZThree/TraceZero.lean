import ZThree.TraceStamp

/-! The zero-step tests guarantee safety and an actual legal
reply for every permitted request. The reply existence assertion
is derived from the failed-trace clause, not assumed for arbitrary
well-formed boards. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {v : Generic W K P} {θ : Query} {c r L : Obj D} {k : M.N}

theorem Win.check (e : Win v G θ c r d) (p : Plays t H v θ)
    (f : Paid v G θ c r L) (h : Obj.before L c) (m : Obj.before u c) (k : M.N) :
    Good t G d ∧ (Call t v G θ L d k u → Answerable t v c r d k u) := by
  obtain ⟨S,rfl,l,o⟩ := e.space.selected.stage
  let w := stamp D.B.zero d k u (top D) (top D) L
  have a : Obj.before w (ordinal S) := by
    have z := (nat_inside D D.B.zero).up o.1
    exact (before_ordinal _ _).mpr (stamp_in l o ((before_ordinal _ _).mp e.before)
      ((before_ordinal _ _).mp m) z z ((before_ordinal _ _).mp h))
  have d' : ¬Lost t v G θ (ordinal S) r w := by
    intro b
    refine e.safe p a ⟨stamp_encoded,?_,?_,b⟩ ?_
    · rw [show depth w=D.B.zero from stamp_depth];exact stamp_state
    · intro n y
      rw [show depth w=D.B.zero from stamp_depth] at y
      exact ((zero_bound A n).not_gt y).elim
    rw [show calls w=L from stamp_calls];exact f
  unfold Lost ChallengeAt at d'
  dsimp only [w] at d'
  rw [stamp_state,stamp_calls,stamp_block,stamp_supplier] at d'
  tauto

theorem Win.good (e : Win v G θ c r d) (p : Plays t H v θ) : Good t G d := by
  have z := Obj.earlier (e.space.selected.ord.1 _ e.space.selected.allowed.2 _ (nat_mem D D.B.zero))
  exact (e.check p (empty_paid _ _ _ _ _) z z D.B.zero).1

theorem Win.next (e : Win v G θ c r d) (p : Plays t H v θ)
    (a : Requested t v G θ c d k u) :
    ∃ w, Obj.before w c ∧ Update t v c r d k u w := by
  have y := e.supplier p a
  have z : Obj.before (invoice t (top D) d k u) c := by
    obtain ⟨S,b,l,o⟩ := e.space.selected.stage
    rw [←b] at y ⊢
    exact (before_ordinal _ _).mpr (invoice_in t l o ((nat_inside D D.B.zero).up o.1)
      ((before_ordinal _ _).mp y))
  have f := a.paid (e.visible p) (empty_paid _ _ _ _ _)
  obtain ⟨w,l,m⟩ := (e.check p f z y k).2 (a.record _)
  exact ⟨w,(actual_part e.present e.space.selected.allowed).mp l,m⟩

#print axioms Win.good
#print axioms Win.next
end GapStudy.ThreeSort.Local.Obj.Lab
