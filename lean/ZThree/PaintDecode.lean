import ZThree.Paint

/-! Decoding the endpoint symbol at a legal literal board. The
closed source of a hot exit is below that endpoint, including
when the exit is pending. -/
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

variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {m n : (digits D t).N}

theorem Visible.decoded_pos (e : Visible t v c r d)
    (h : Arith.Moves.on A (sheet d) m) :
    pos (actualCode c d) m=replaceAt (top D) c (pos d m) := e.board.relabel _ _ h

theorem Visible.decode_plain (e : Visible t v c r d)
    (h : Arith.Moves.on A (sheet d) m) (q : pos d m≠top D) :
    pos (actualCode c d) m=pos d m := (e.decoded_pos h).trans (retained q)

theorem Visible.decode_sorted (e : Visible t v c r d) (k : Obj.before d c)
    (h : edge A (sheet d) m n) : Follows t (actualCode c d) m n := by
  unfold Follows
  erw [rebase_sheet,e.decoded_pos h.left,e.decoded_pos h.right]
  have t := e.follows _ _ h
  refine ⟨?_,fun q => congrArg _ (t.2 q)⟩
  intro q
  have a := t.1 q
  rw [retained a.1]
  by_cases p : pos d n=top D
  · rw [p,replaced]
    exact trans (e.board.pos_lt h.left) k
  rw [retained p]
  exact a.2.resolve_left p

theorem Visible.decode_ranks (e : Visible t v c r d) (k : Obj.before d c)
    (h : Arith.Moves.on A (sheet d) m) :
    RankLt (pos (actualCode c d) m) (Arith.Moves.slot A (sheet d) m) c r := by
  by_cases p : pos d m=top D
  · exact .inr ⟨by erw [e.decoded_pos h,p,replaced],(e.room _ h).2 p⟩
  exact .inl (by erw [e.decode_plain h p];exact trans (e.board.pos_lt h) k)

theorem Visible.decode_selected (e : Visible t v c r d) (p : v.position c)
    (h : Arith.Moves.on A (sheet d) m) : v.position (pos (actualCode c d) m) := by
  erw [e.decoded_pos h]
  by_cases l : pos d m=top D
  · rw [l,replaced];exact p
  rw [retained l]
  exact e.position h l

theorem Visible.relay_pos (e : Visible t v c r d)
    (p : Arith.Moves.on A (sheet d) m) (h : Arith.Moves.hot A (sheet d) m) :
    pos (actualCode c d) m=pos d m ∧
    pos (actualCode c d) (Arith.Moves.e A (sheet d) m)=pos d (Arith.Moves.e A (sheet d) m) ∧
    pos (actualCode c d) (Arith.Moves.p A (sheet d) m)=pos d (Arith.Moves.p A (sheet d) m) := by
  have k := e.hot m p h
  have a := (e.board.live.1.link m p h).source
  exact ⟨e.decode_plain p k.1,e.decode_plain a.right k.2.1,e.decode_plain a.left k.2.2.1⟩

theorem Visible.decode_held (e : Visible t v c r d) (m' : v.position c) (l : Obj.before d c)
    (p : Arith.Moves.on A (sheet d) m) (h : Arith.Moves.hot A (sheet d) m) :
    Held (pos d (Arith.Moves.e A (sheet d) m)) c (J d m) := by
  rcases (e.board.live.1.stem.max m p).eq_or_lt with w|w
  · exact (e.held_tip m' l h w).held
  obtain ⟨j,a⟩ := Stem.nextPoint A _ _ e.board.live.1.stem p w
  have k := (e.held_next m' l h a).held
  by_cases f : pos d j=top D
  · rwa [f,replaced] at k
  rw [retained f] at k
  exact k.up (trans (e.board.pos_lt a.right) l)

#print axioms Visible.decode_held
end GapStudy.ThreeSort.Local.Obj.Lab
