import ZThree.RenderReply

/-! Decoding a successful query gives a physical reply with the
entire numerical and set-valued record. The same physical reply
can later be rendered under a different legal bound. -/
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
    {k m n : (digits D t).N}

theorem Update.read_copy (q : Update t v c r d k u w) (a : Board t u) :
    Copies t k (actualCode (localCut t c d k) u) (actualCode c w) := by
  unfold Copies
  erw [rebase_sheet]
  intro i l h
  have m := q.copy _ l h
  have y := (q.step.low _ l).on.mpr h
  erw [q.result.decoded_pos h,m.1,a.relabel (top D) (localCut t c d k) y,rebase_J,rebase_J]
  exact ⟨expose_twice _ _ _,m.2⟩

theorem Update.read_old (q : Update t v c r d k u w) (a : Board t d) :
    OldPoints t (actualCode c d) k (actualCode c w) := by
  unfold OldPoints
  erw [rebase_sheet]
  intro i l h
  erw [q.result.decoded_pos (q.step.reply.track.icon l).marked,q.bases i l h,
    a.relabel (top D) c l]

theorem Update.read_new (q : Update t v c r d k u w) :
    NewPoints t (actualCode c d) k (actualCode c w) := by
  unfold NewPoints
  erw [rebase_sheet,rebase_sheet]
  intro i h l y j n
  have z := q.new i h l y j n
  have f := q.step.reply
  have m := n.trans (f.track.distance h l)
  constructor
  · intro b
    have p := (f.sideBefore h l y (m.trans (le_add_of_nonneg_right (zero_bound _ _)))).1
    have t := f.track.present h l n
    erw [q.result.decode_plain p (z.1 b).1,q.result.decode_plain t (z.1 b).2.1,rebase_J]
    exact z.1 b
  intro e
  have t := (f.sideBefore h l y (add_le_add_left m 1)).1
  erw [q.result.decode_plain t (z.2 e).1,rebase_J,rebase_J]
  exact z.2 e

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Update.physical (q : Update t v c r d k u w) (e : Requested t v G θ c d k u)
    (p : Plays t H v θ) (b : Workspace v c) (z : Obj.before d c) (j : Obj.before w c)
    (a : Visible t v c r d) :
    Result t v (actualCode c d) k (actualCode (localCut t c d k) u) (actualCode c w) := by
  have m : W.has (localCut t c d k) :=
    (e.cutBelow a z).elim (Scope.lower b.present) (fun h => h.symm ▸ b.present)
  have y := (p.read m e.2.facts.2.2.2 e.2.facts.2.1 e.2.facts.2.2.1).mp e.2
  refine ⟨?_,q.result.real_paint H b j,q.read_copy y.1.board,q.read_old a.board,q.read_new⟩
  rw [rebase_sheet,rebase_sheet,rebase_sheet]
  exact q.step

theorem Cert.reply (q : Cert v G θ c r d) (e : Challenge t v G θ d k u)
    (p : Plays t H v θ) (h : W.has c) :
    ∃ w, Result t v d k u w ∧ Cert v G θ c r w := by
  have a := q.literal p h
  have l := q.paint p h
  have z := e.render p l (q.owned H h) (q.room p h)
  obtain ⟨w,y,g⟩ := a.answer p z
  have m := y.physical z p a.space a.before g.before (a.visible p)
  have f : localCut t c (display c d) k = cutAt t d k := l.cut_actual e.boundary.gate c
  rw [l.roundtrip,f,(e.paint l.base (q.owned H h) p).roundtrip] at m
  exact ⟨_,m,g.actual⟩

#print axioms Cert.reply
end GapStudy.ThreeSort.Local.Obj.Lab
