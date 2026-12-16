import ZThree.LabelOrder

/-! Positions and outgoing maps at an endpoint of slot zero.
Only the final pending map can exceed the stage already
containing the last real position. -/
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

variable {v : Generic W K P} {c r : Obj D}
    {m n : (digits D t).N}

theorem top_not_position (v : Generic W K P) : ¬v.position (top D) :=
  fun e => nat_zero _ e.allowed.2

theorem Visible.zero_low (e : Visible t v c (top D) d) (p : Arith.Moves.on A (sheet d) m) :
    pos d m≠top D := fun a => nat_zero _ ((e.room _ p).2 a)

theorem Visible.position (e : Visible t v c r d) (p : Arith.Moves.on A (sheet d) m)
    (t : pos d m≠top D) : v.position (pos d m) := ((e.room _ p).1).resolve_left t

theorem Visible.zero_position (e : Visible t v c (top D) d)
    (p : Arith.Moves.on A (sheet d) m) : v.position (pos d m) :=
  e.position p (e.zero_low p)

theorem Visible.hot_data (e : Visible t v c r d) (p : Arith.Moves.on A (sheet d) m)
    (h : Arith.Moves.hot A (sheet d) m) :
    Pass v (pos d (Arith.Moves.e A (sheet d) m)) (pos d (Arith.Moves.p A (sheet d) m))
      (pos d m) (J d m) := (e.hot m p h).2.2.2.1

theorem Visible.held_next (e : Visible t v c r d) (o : v.position c) (p : Obj.before d c)
    (h : Arith.Moves.hot A (sheet d) m) (a : edge A (sheet d) m n) :
    Arrow v (pos d (Arith.Moves.e A (sheet d) m)) (replaceAt (top D) c (pos d n))
      (pos d (Arith.Moves.p A (sheet d) m)) (pos d m) (J d m) := by
  refine ⟨e.hot_data a.1 h,?_⟩
  have l := (e.hot m a.1 h).2.2.2.2.2.2 n a
  rcases l with ⟨k,w⟩|⟨k,w⟩
  · rw [k,replaced]
    exact ⟨trans (e.board.map_lt a.1 h) p,((room_actual o.allowed).mp w).2⟩
  rwa [retained k]

theorem Visible.held_tip (e : Visible t v c r d) (o : v.position c) (p : Obj.before d c)
    (h : Arith.Moves.hot A (sheet d) m) (a : m=tip A (sheet d)) :
    Arrow v (pos d (Arith.Moves.e A (sheet d) m)) c
      (pos d (Arith.Moves.p A (sheet d) m)) (pos d m) (J d m) := by
  have b : Arith.Moves.on A (sheet d) m := a.symm ▸ e.board.live.1.stem.top
  have l := (e.hot m b h).2.2.2.2.2.1 a
  exact ⟨e.hot_data b h,trans (e.board.map_lt b h) p,((room_actual o.allowed).mp l).2⟩

#print axioms Visible.held_next
#print axioms Visible.held_tip
end GapStudy.ThreeSort.Local.Obj.Lab
