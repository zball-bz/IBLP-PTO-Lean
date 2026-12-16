import ZThree.TransferData

/-! A blue successor cannot acquire intermediate vertices:
two equal positions at consecutive slots have no place for an
additional active rank. -/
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

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Paint.no_room (p : Paint t v d) (H : Gauge W K P G) (w : W.has d)
    (a : Arith.Moves.on A (sheet d) i₀) (b : Arith.Moves.on A (sheet d) j₀)
    (e : pos d i₀=pos d j₀)
    (f : Arith.Moves.slot A (sheet d) j₀=(A).raw.S (Arith.Moves.slot A (sheet d) i₀))
    (m : Arith.Moves.on A (sheet d) n) (l : i₀ < n) (k : n < j₀) : False := by
  have h := p.nonlater H w a m l.le
  have d' := p.nonlater H w m b k.le
  rw [←e] at d'
  have q : pos d i₀=pos d n := by
    rcases h with h|h
    · exact (d'.elim (fun z => irrefl _ (trans h z)) (fun z => irrefl _ (z ▸ h))).elim
    exact h
  have f' := p.base.rank p.ordered H w a m l
  have g := p.base.rank p.ordered H w m b k
  have t₁ := (f'.resolve_left fun z => z.ne q).2
  have t₂ := (g.resolve_left fun z => z.ne (q.symm.trans e)).2
  exact t₁.not_ge ((lt_next _ _ _).mp (t₂.trans_eq f))

theorem Travel.blue (s : Travel t v d k w) (H : Gauge W K P G) :
    Blue A (sheet d) k (sheet w) := by
  intro i n l m
  have g := s.numeric
  have e := g.src.1.stem.parent _ n l
  have f := (g.src.1.stem.follow _ _ e).resolve_left m
  have x := (g.track.icon e.left)
  have y := g.track.icon n
  have a := s.points _ e.left
  have b := s.points _ n
  have q := a.trans (((s.entry.sorted _ _ e).2 m).trans b.symm)
  have t' := y.slot.trans (f.trans (congrArg _ x.slot.symm))
  rcases (zero_bound A (midLen A k (sheet d) (sheet w) i)).eq_or_lt with r|r
  · exact r.symm
  have p := (g.arc n l).head
  have t := g.part_before n l (Arith.Moves.succ_le.mpr r)
  rw [zero_add] at t
  exact (s.exit.no_room H s.present x.marked y.marked q t' p.right p.lt t).elim

#print axioms Travel.blue
end GapStudy.ThreeSort.Local.Obj.Lab
