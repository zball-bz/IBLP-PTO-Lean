import PanelJoin.Make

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
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}


/-! The only fresh obligations at an attachment concern the last
edge and the optional new outgoing map. Old open and closed relays
are inherited using equality of the computed tables. -/
namespace Joined
variable (a0 : Joined t d s) (p0 : Paint t v d)
local notation "N" => nxt A (sheet d)
local notation "T" => tip A (sheet d)

include a0 p0
theorem follows (last : Follows t s T N) (e : edge A (sheet s) m n) :
    Follows t s m n := by
  have b := p0.base.live.1.stem
  rcases a0.numeric.split b e with h|⟨rfl,rfl⟩
  · unfold Follows
    erw [a0.positions _ h.left,a0.positions _ h.right,←(a0.numeric.node b h.right).slot h.right]
    exact p0.sorted _ _ h
  exact last

theorem old_source (h : Arith.Moves.on A (sheet d) m) (z : hot A (sheet d) m) :
    pos s (Arith.Moves.e A (sheet s) m)=pos d (Arith.Moves.e A (sheet d) m) ∧
    pos s (Arith.Moves.p A (sheet s) m)=pos d (Arith.Moves.p A (sheet d) m) := by
  have b := p0.base.live.1
  have u := b.link _ h z
  have l := b.stem.below h
  have i := (zero_bound _ _).trans_lt u.pLt
  erw [a0.numeric.early.e i l,a0.numeric.early.p i l]
  exact ⟨a0.positions _ u.source.right,a0.positions _ u.source.left⟩

theorem link (h : Arith.Moves.on A (sheet d) m) (z : hot A (sheet s) m) :
    Pass v (pos s (Arith.Moves.e A (sheet s) m)) (pos s (Arith.Moves.p A (sheet s) m))
      (pos s m) (J s m) := by
  have b := a0.numeric.node p0.base.live.1.stem h
  have u := (b.hot h).mpr z
  obtain ⟨y,f⟩ := a0.old_source p0 h u
  erw [y,f,a0.positions _ h,a0.relays _ h u]
  exact p0.relay _ h u

theorem held (e : RoomFor t (pos s N) r d) (u : edge A (sheet s) m n)
    (z : hot A (sheet s) m) :
    Held (pos s (Arith.Moves.e A (sheet s) m)) (pos s n) (J s m) := by
  have b := p0.base.live.1.stem
  have g : Arith.Moves.on A (sheet d) m :=
    (a0.numeric.early.before _ (u.lt.trans_le (a0.numeric.limit b u.right))).on.mpr u.left
  have p := ((a0.numeric.node b g).hot g).mpr z
  erw [a0.relays _ g p,(a0.old_source p0 g p).1]
  rcases a0.numeric.split b u with h|⟨rfl,rfl⟩
  · erw [a0.positions _ h.right]
    exact p0.given _ _ h p
  exact e.arrows _ g p

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem full (H : Gauge W K P G) (p1 : Board t s) (wd : W.has d) (ws : W.has s)
    (h : Arith.Moves.on A (sheet d) m) (z : hot A (sheet s) m) :
    AllBelow (pos s (rho A (sheet s) m)) (rayAt s (rho A (sheet s) m) m) := by
  have b := p0.base.live.1
  have k := a0.numeric.node b.stem h
  have e := (k.hot h).mpr z
  have q := b.link _ h e
  erw [←k.rho h e,a0.ray H p0.base p1 wd ws q.stack,
    a0.positions _ (q.dest b).1]
  exact p0.full _ h e

theorem paint (H : Gauge W K P G) (p1 : Board t s) (wd : W.has d) (ws : W.has s)
    (m : v.position (pos s N)) (f : Follows t s T N) (e : RoomFor t (pos s N) r d)
    (last : hot A (sheet s) N →
      Pass v (pos s (Arith.Moves.e A (sheet s) N)) (pos s (Arith.Moves.p A (sheet s) N))
        (pos s N) (J s N) ∧
      AllBelow (pos s (rho A (sheet s) N)) (rayAt s (rho A (sheet s) N) N)) :
    Paint t v s := by
  refine ⟨p1,?_,fun _ _ => a0.follows p0 f,?_,?_,fun _ _ => a0.held p0 e⟩
  · intro i x
    rcases a0.numeric.marked _ x with g|rfl
    · erw [a0.positions _ g];exact p0.selected _ g
    exact m
  · intro i x y
    rcases a0.numeric.marked _ x with g|rfl
    · exact a0.link p0 g y
    exact (last y).1
  intro i x y
  rcases a0.numeric.marked _ x with g|rfl
  · exact a0.full p0 H p1 wd ws g y
  exact (last y).2

#print axioms paint
end Joined

end GapStudy.ThreeSort.Local.Obj.Lab
