import ZThree.ReplyHeight

/-! Displaying an actual reply preserves every low attachment,
the old family bases and the initial maps at new hot exits. -/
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

theorem Result.show_copy (q : Result t v d k u w)
    (p : Paint t v d) (a : RoomFor t c r d) (l : Paint t v u)
    (h : RoomFor t (cutAt t d k) (cutSlot t d k) u) :
    LowerCopy t (display c d) k (display (cutAt t d k) u) (display c w) := by
  unfold LowerCopy
  erw [rebase_sheet]
  intro i j m
  have b := (q.step.low i j).on.mpr m
  have z := q.copy i j m
  erw [q.paint.base.relabel c (top D) m,z.1,l.base.relabel (cutAt t d k) (top D) b,
    p.cut_stored q.step.reply.gate,rebase_J,rebase_J]
  exact ⟨(tag_twice (h.upper b) (a.upper q.step.reply.gate.cut) (l.actual b)).symm,z.2⟩

theorem Result.show_old (q : Result t v d k u w) (p : Paint t v d) (c : Obj D) :
    OldPoints t (display c d) k (display c w) := by
  unfold OldPoints
  erw [rebase_sheet]
  intro i h m
  erw [p.base.relabel c _ h,q.paint.base.relabel c _ (q.step.reply.track.icon h).marked,
    q.bases i h m]

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Result.show_new (q : Result t v d k u w) (H : Gauge W K P G)
    (a : RoomFor t c r d) (h : RoomFor t c r w) (f : W.has w) :
    NewPoints t (display c d) k (display c w) := by
  unfold NewPoints
  erw [rebase_sheet,rebase_sheet]
  intro i b l p j m
  have k' := q.step.reply
  have e := (k'.track.distance b l)
  have v' := m.trans e
  have z := q.new i b l p j m
  have d' := k'.track.present b l m
  constructor
  · intro l'
    have k := (z.1 l').2.2
    have b' := (k'.sideBefore b l p (v'.trans (le_add_of_nonneg_right (zero_bound _ _)))).1
    have a' := a.arrows i b p
    erw [q.paint.display_old b' (trans k.bounds.1 a'.1),
      q.paint.display_old d' (a'.bound k),rebase_J]
    exact z.1 l'
  intro k
  have l' := k'.sideBefore b l p (add_le_add_left v' 1)
  have y := q.paint.before_hot H f h l'.1 d' k
    (l'.2.le.trans (by exact le_add_of_nonneg_right (zero_bound _ _)))
  erw [q.paint.display_old l'.1 y,rebase_J,rebase_J]
  exact z.2 k

theorem Result.render (q : Result t v d k u w) (e : Challenge t v G θ d k u)
    (p : Plays t H v θ) (a : Paint t v d) (h : W.has d) (z : W.has w)
    (b : Workspace v c) (j : Here r) (l : RoomFor t c r d) :
    Update t v c r (display c d) k (display (cutAt t d k) u) (display c w) := by
  have m := q.bound e p a h z b j l
  refine ⟨?_,q.paint.visible H z b m,
    q.show_copy a l (e.paint a.base h p) (e.room a.base h p),q.show_old a c,q.show_new H l m z⟩
  rw [rebase_sheet,rebase_sheet,rebase_sheet]
  exact q.step

#print axioms Result.render
end GapStudy.ThreeSort.Local.Obj.Lab
