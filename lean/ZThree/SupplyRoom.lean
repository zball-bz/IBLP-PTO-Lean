import ZThree.LabelRoom

/-! The endpoint challenge at the first nonzero slot has its
supplier in *every* fixed stage containing the old board. The
last real position is prescribed by the old parent. Every other
real position is no later, every nonfinal map belongs to its
child's stage, and the last map has bounded outputs. -/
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

variable {v : Generic W K P} {c r : Obj D} {k : (digits D t).N}
    {S : Space D}

omit [OrderedBasis D] in
theorem replace_itself (d u : Obj D) : replaceAt d d u=u := by
  unfold replaceAt
  split <;> simp_all

theorem Offered.at_parent (e : Offered t d k u) (q : Board t d)
    (h : cutAt t d k=top D) :
    pos u (tip A (sheet u))=pos d (Arith.Moves.q A (sheet d) (Arith.Moves.P A k)) := by
  have n := q.live.1.stem.parent _ e.gate.cut e.gate.pos
  have m := e.points _ n.1 n.2.2.1
  rw [h,replace_itself] at m
  rw [e.supply.endAt]
  exact m

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Visible.low_route (a : Visible t v c (top D) u) (H : Gauge W K P G) (q : W.has u)
    (m : Inside S (pos u (tip A (sheet u)))) :
    ∀ i, Arith.Moves.on A (sheet u) i → Inside S (pos u i) := by
  intro i p
  rcases (a.board.live.1.stem.max _ p).eq_or_lt with rfl|b
  · exact m
  have h := a.board.rank a.follows H q p a.board.live.1.stem.top b
  rcases h with h|h
  · exact m.before (h.2.resolve_left (a.zero_low a.board.live.1.stem.top))
  exact h.1.symm ▸ m

theorem Offered.inside (e : Offered t d k u) (H : Gauge W K P G) (q : Board t d)
    (h : cutAt t d k=top D) (w : Workspace v c) (u' : before u c)
    (a : Visible t v c (top D) u) (m : W.has (ordinal S)) (l : FixedPos W K (ordinal S))
    (o : Inside S d) : Inside S u := by
  have r := Scope.lower w.present u'
  have y := ordinal_lt.mp (l.allowed H.force.data.toWorking).2
  have t' := a.low_route H r (S:=S)
    (by rw [e.at_parent q h];exact pos_in y o _)
  refine a.board.inside H m (l.limit H.force.data.toWorking) y r t' ?_
  intro i f p
  rcases (a.board.live.1.stem.max _ f).eq_or_lt with g|g
  · subst i
    have A' := a.held_tip w.selected u' p rfl
    have n := a.board.live.1.link _ f p
    have d' := A'.fits w.present (a.zero_position n.source.2.1) m l (e.limited p)
      (line_in y o _)
    exact (before_ordinal _ _).mp d'.held.1
  obtain ⟨j,v⟩ := Stem.nextPoint A _ _ a.board.live.1.stem f g
  have b := (a.held_next w.selected u' p v).held.1
  rw [retained (a.zero_low v.2.1)] at b
  exact (t' j v.2.1).before b

#print axioms Offered.inside
end GapStudy.ThreeSort.Local.Obj.Lab
