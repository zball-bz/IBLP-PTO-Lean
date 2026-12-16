import ZThree.SeatDefense
import PanelRow.Stable

/-! The original tip separates the old blue stretch from every
new point. The twin of the minimum has slot zero, hence it
cannot lie on the old stretch. This proof also handles an open
staircase without requiring the first row to be a quadruple. -/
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

open Terms
variable {δ β : Obj D} {R : (digits D t).N} {ψ : Query}

structure BlueBand (t : History.TrueArithmetic M) (s : Obj D) (a l : (digits D t).N) (δ β : Obj D) : Prop where
  split : Arith.Moves.on (digits D t) (sheet s) l
  value : pos s l=β
  old : ∀ i, Arith.Moves.on (digits D t) (sheet s) i → a ≤ i → i<l → pos s i=δ

theorem BlueBand.next (h : BlueBand t s i₀ l δ β) (p : Board t s) (q : Quiet t β r s w) :
    BlueBand t w i₀ l δ β := by
  have x := q.1.joined
  have a := x.numeric.inOld p.live.1.stem h.split
  refine ⟨a,(x.positions _ h.split).trans h.value,?_⟩
  intro i m k e
  have y := e.trans (p.live.1.stem.below h.split)
  have n := (x.numeric.marked _ m).resolve_right y.ne
  exact (x.positions _ n).trans (h.old _ n k e)

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Paint.final_band (p : Paint t v d) (H : Gauge W K P G) (wd : W.has d)
    (a : RoomFor t β r d) (b : Arith.Moves.on A (sheet d) i₀)
    (z : pos d i₀=β) (f : Arith.Moves.on A (sheet d) n) (l : i₀≤n) :
    pos d n=β := by
  apply (a.upper f).resolve_left
  intro y
  have q := p.nonlater H wd b f l
  erw [z] at q
  exact q.elim (fun h => irrefl _ (trans h y)) (fun h => irrefl _ (h ▸ y))

theorem Moved.band (u : Moved t d s β (0 : (A).N)) (p : Plays t H v θ) (wc : W.has c)
    (q : Cert v G θ c r d) (b : Arith.Moves.on A (sheet d) i₀) (z : Lab.pos d i₀=c) :
    BlueBand t s i₀ (tip A (sheet d)) c β := by
  have h := q.paint p wc
  have g := u.fold.numeric
  have m := g.inside h.base.live.1.stem.top u.final.ge
  refine ⟨m,by erw [←u.final,u.pos],?_⟩
  intro i s0 l n
  exact (u.fold.positions _ s0 (n.trans_eq u.final.symm)).trans
    (h.final_band H (q.owned H wc) (q.room p wc) b z (g.sub s0) l)

namespace BlueBand
variable (h0 : BlueBand t s i₀ l δ β)
    (a0 : Arith.Moves.Work (digits D t) (sheet s) R) (e : minPt (digits D t) R=i₀) (b0 : pivot (digits D t) R<l)
include h0 a0 e b0

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem anchors : pos s (minPt A R)=δ ∧ pos s (pivot A R)=δ :=
  ⟨h0.old _ a0.first e.ge (a0.form.lt.trans b0),h0.old _ a0.cut
    (e.symm.le.trans a0.form.lt.le) b0⟩

theorem label (H : Gauge W K P G) (p : Paint t v s) (ws : W.has s)
    (x : RoomFor t β r s) (g : Obj D) : RowLabel t s R β g := by
  have top : l≤Arith.Moves.head A R := by
    by_contra! lt
    have y := h0.old _ a0.imageHead (e.symm.le.trans (a0.form.lt.trans a0.form.far).le) lt
    have u := (a0.twin _ _ _ a0.form.first).slot.trans a0.zero
    have z := p.fresh H ws a0.cut a0.imageHead a0.form.far u
    erw [(h0.anchors a0 e b0).2,y] at z
    exact irrefl _ z
  refine ⟨a0,?_,?_⟩
  · intro i j z v0
    have f := cell_data A _ _ _ _ _ a0.form v0
    have j' := (a0.arrows _ _ _ v0).left
    have l0 := h0.old _ j' (e.symm.le.trans f.1)
      ((f.2.1.trans_le f.2.2.1).trans b0)
    have z0 := p.final_band H ws x h0.split h0.value (a0.twin _ _ _ v0).marked
      (top.trans f.2.2.2.1)
    exact .inr ⟨l0.trans (h0.anchors a0 e b0).2.symm,z0⟩
  intro i j z v0 v1
  have f := cell_data A _ _ _ _ _ a0.form v0
  have y := a0.arrows _ _ _ v0
  have l₀ := e.symm.le.trans f.1
  have l₁ := f.2.2.1.trans_lt b0
  have r0 := h0.old _ y.left l₀ (f.2.1.trans l₁)
  have r1 := h0.old _ y.right (l₀.trans f.2.1.le) l₁
  have u := p.fresh H ws y.left y.right y.lt v1
  erw [r0,r1] at u
  exact (irrefl _ u).elim
end BlueBand
#print axioms BlueBand.label
end GapStudy.ThreeSort.Local.Obj.Lab
