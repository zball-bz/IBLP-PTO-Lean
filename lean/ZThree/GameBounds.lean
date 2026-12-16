import ZThree.PhysicalRequest
import PanelCut.Back

/-! Positions retained at old bases and the actual scope of
newly inserted positions in every physical reply. -/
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

theorem RankLt.follow (h : Here r) (p : RankLt d m u (natObj D n))
    (q : RankLt u n c r) : RankLt d m c r := by
  rcases p with p|⟨rfl,p⟩ <;> rcases q with q|⟨rfl,q⟩
  · exact .inl (Obj.trans p q)
  · exact .inl p
  · exact .inl q
  exact .inr ⟨rfl,(member_ord (ordinal_ord _) h).1 _ q _ p⟩

theorem RoomFor.cut (a : RoomFor t c r d) (e : Gate A k (sheet d)) :
    RankLt (cutAt t d k) (Arith.Moves.slot A (sheet d) (Arith.Moves.P A k)) c r :=
  a.ranks _ e.cut

theorem Result.icon_all (q : Result t v d k u w) (g : SuppliesBoard t d k u)
    (a : Arith.Moves.on A (sheet d) m) : pos w (Arith.Moves.φ A k m)=pos d m := by
  rcases lt_or_ge m (Arith.Moves.P A k) with l|l
  · have h := g.gate.strict a g.gate.cut l
    exact (q.copy _ h (q.step.reply.track.icon a).marked).1.trans (g.points _ a l)
  exact q.bases _ a l

theorem Result.ranks (q : Result t v d k u w)
    (a : RoomFor t c r d) (b : RoomFor t (cutAt t d k) (cutSlot t d k) u)
    (j : Here r) (h : Arith.Moves.on A (sheet w) m) :
    RankLt (pos w m) (Arith.Moves.slot A (sheet w) m) c r := by
  rcases lt_or_ge m (Arith.Moves.φ A k (Arith.Moves.P A k)) with l|l
  · have i := q.step.low m l
    have f := i.on.mpr h
    erw [(q.copy m l h).1,←i.slot f]
    exact (b.ranks _ f).follow j (a.cut q.step.reply.gate)
  obtain ⟨i,j,h',d',p,rfl⟩ := q.step.reply.locate l h
  rcases (zero_bound A j).eq_or_lt with y|y
  · erw [←y,add_zero,q.bases i h' d',(q.step.reply.track.icon h').slot]
    exact a.ranks _ h'
  have g : hot A (sheet d) i := by
    apply Classical.byContradiction;intro f
    exact y.not_ge (p.trans_eq (width_cold f))
  exact .inl ((a.arrows i h' g).bound (((q.new i h' d' g j p).1 y).2.2))

#print axioms Result.ranks
end GapStudy.ThreeSort.Local.Obj.Lab
