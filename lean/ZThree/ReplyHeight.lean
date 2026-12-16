import ZThree.GameBounds

/-! Inheriting the admissible rank of a reply. Individual
nonfinal maps are bounded by the next real position. Only the
pending graph at the very end needs a separate argument. -/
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

theorem Paint.canopy (p : Paint t v d)
    (s : ∀ i, Arith.Moves.on A (sheet d) i →
      RankLt (pos d i) (Arith.Moves.slot A (sheet d) i) c r)
    (h : ∀ i, i=tip A (sheet d) → hot A (sheet d) i →
      Held (pos d (Arith.Moves.e A (sheet d) i)) c (J d i)) :
    RoomFor t c r d := by
  refine ⟨s,?_⟩
  intro i m y
  rcases (p.base.live.1.stem.max _ m).eq_or_lt with e|e
  · exact h _ e y
  obtain ⟨j,l⟩ := Stem.nextPoint A _ _ p.base.live.1.stem m e
  have k := p.given i j l y
  exact (s j l.right).elim k.up (fun z => z.1 ▸ k)

theorem reduce_target (p : Held s c g) (z : Segment s g)
    (b : v.position c) (k : before s c) (a : v.position d)
    (l : before d s ∨ d=s) : Held d c (trim d g) := by
  rcases l with h|rfl
  · obtain ⟨S,rfl,m,w⟩ := b.stage
    have e := (before_ordinal _ _).mp (trans h k)
    exact ⟨(before_ordinal _ _).mpr (trim_inside m e ((before_ordinal _ _).mp p.1)),
      p.2.smaller m (inside_ordinal.mpr w) e h (earlier a.allowed.2)⟩
  rw [z.trim_self];exact p

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Result.side_le (q : Result t v d k u w) (g : SuppliesBoard t d k u)
    (H : Gauge W K P G) (b : W.has w)
    (a : Arith.Moves.on A (sheet d) m) (l : Arith.Moves.P A k ≤ m)
    (h : hot A (sheet d) m) (j : n ≤ len A (pad A k m)+1) :
    before (pos w (side A k m n)) (pos d (Arith.Moves.e A (sheet d) m)) ∨
    pos w (side A k m n)=pos d (Arith.Moves.e A (sheet d) m) := by
  have r := q.step.reply
  have y := (r.src.1.link _ a h).source.right
  have s := (r.sideBefore a l h j).1
  rw [←q.icon_all g y]
  refine q.paint.nonlater H b s (r.track.icon y).marked ?_
  rw [r.toSide a l h]
  rw [r.hotPad a l h] at j
  change n ≤ midLen A k (sheet d) (sheet w) (Arith.Moves.e A (sheet d) m)+1 at j
  rcases j.eq_or_lt with u|z
  · rw [u];exact (Reply.partEnd A k (sheet d) (sheet w) _).le
  have e := (r.src.1.link _ a h).source.lt
  exact (r.part_before y ((zero_bound _ _).trans_lt e) (Arith.Moves.lt_succ.mp z)).le

theorem Result.bound (q : Result t v d k u w) (e : Challenge t v G θ d k u)
    (p : Plays t H v θ) (a : Paint t v d) (h : W.has d) (z : W.has w)
    (b : Workspace v c) (j : Here r) (k' : RoomFor t c r d) : RoomFor t c r w := by
  have m := q.step.reply
  refine q.paint.canopy (fun _ => q.ranks k' (e.room a.base h p) j) ?_
  intro i w' l
  subst i
  have y := m.src.1.stem.top
  have r := m.tipHot.mp l
  have n := m.src.1.link _ y r
  have d' := m.track.distance y m.last
  rw [m.track.tip] at l ⊢
  have u := ((q.new _ y m.last r _ le_rfl).2 l).2
  rw [u,m.center m.last (m.src.1.stem.bounded _ y) d']
  have x := (m.sideBefore y m.last r (add_le_add_left d' 1)).1
  exact reduce_target (k'.arrows _ y r) (a.relay _ y r).toSegment b.selected
    (a.before_hot H h k' n.source.right y r n.eLt.le) (q.paint.selected _ x)
    (q.side_le e.boundary H z y m.last r (add_le_add_left d' 1))

#print axioms Result.bound
end GapStudy.ThreeSort.Local.Obj.Lab
