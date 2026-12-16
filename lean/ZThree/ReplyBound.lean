import ZThree.LabClosure

/-! A reply is bounded by its ground inputs. It is not
presupposed to belong to their smaller stage. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {S : Space D} {v : Generic W K P} {r c : Obj D}

theorem pos_in (o : counts D < S) (a : Inside S d) (i : M.N) : Inside S (pos d i) :=
  closed_data o (labels_in o a) (val_prior _ _)

theorem line_in (o : counts D < S) (a : Inside S d) (i : M.N) : Inside S (J d i) :=
  closed_data o (arrows_in o a) (val_prior _ _)

omit [OrderedBasis D] in
theorem replace_in (z : Obj D) (a : Inside S d) (b : Inside S s) : Inside S (replaceAt z d s) := by
  unfold replaceAt
  split <;> assumption

variable {t} {k : (digits D t).N}

theorem Update.position_in (h : Update t v c r d k u w)
    (o : counts D < S) (l : Inside S d) (m : Inside S u)
    (x : (A).N) (a : Arith.Moves.on A (sheet w) x) : Inside S (pos w x) := by
  rcases lt_or_ge x (Arith.Moves.φ A k (Arith.Moves.P A k)) with b|b
  · rw [(h.copy _ b a).1]
    exact replace_in _ (pos_in o l _) (pos_in o m _)
  obtain ⟨i,j,p,z,u,rfl⟩ := h.step.reply.locate b a
  rcases (zero_bound A j).eq_or_lt with e|e
  · rw [←e,add_zero,h.bases _ p z]
    exact pos_in o l _
  have g : hot A (sheet d) i := by
    apply Classical.byContradiction;intro f
    exact e.not_ge (u.trans_eq (width_cold f))
  have y := ((h.new _ p z g _ u).1 e).2.2
  exact (line_in o l _).before y.bounds.2


theorem Update.arrow_in (h : Update t v c r d k u w)
    (H : Gauge W K P G) (q : W.has (ordinal S)) (f : Limit S) (o : counts D < S)
    (l : Inside S d) (m : Inside S u) (p : W.has w)
    (x : (A).N) (a : Arith.Moves.on A (sheet w) x) (e : hot A (sheet w) x) :
    Inside S (J w x) := by
  rcases lt_or_ge x (Arith.Moves.φ A k (Arith.Moves.P A k)) with b|b
  · rw [(h.copy _ b a).2 e]
    exact line_in o m _
  have y := h.result.board
  have g := within_table t H q f o (Scope.lower p y.body.fields.1) y.labels
    (Arith.size A (raw A (sheet w))) y.live.1.stem.bounded (h.position_in o l m)
  obtain ⟨i,j,c,z,t',rfl⟩ := h.step.reply.locate b a
  have p' : hot A (sheet d) i := by
    apply Classical.byContradiction;intro r
    have w := le_antisymm (t'.trans_eq (width_cold r)) (zero_bound _ _)
    rw [w,add_zero] at e
    exact h.step.reply.track.idle _ c z r e
  rw [((h.new _ c z p' _ t').2 e).2]
  exact trim_inside f (closed_data o g (val_prior _ _)) (line_in o l _)

theorem Update.inside [_root_.Countable M.R] [_root_.Countable M.F]
    (h : Update t v c r d k u w)
    (H : Gauge W K P G) (q : W.has (ordinal S)) (f : Limit S) (o : counts D < S)
    (l : Inside S d) (m : Inside S u) (p : W.has w) : Inside S w :=
  h.result.board.inside H q f o p (h.position_in o l m) (h.arrow_in H q f o l m p)

#print axioms Update.inside
end GapStudy.ThreeSort.Local.Obj.Lab
