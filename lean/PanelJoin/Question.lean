import PanelJoin.Joined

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


/-! A challenge below the new row has the identical supplier
and internal clock on the shorter board. The range restriction
on the supplier refers to the same stored arrow. -/
namespace Joined
variable (a0 : Joined t d s) (p0 : Board t d) (q0 : Challenge t v G θ s k u)
local notation "N" => nxt A (sheet d)
local notation "L" => Arith.Moves.P A k
include a0 p0 q0

theorem old (l : L < N) : Challenge t v G θ d k u := by
  have y := q0.boundary
  have b := p0.live.1.stem
  obtain ⟨j,z⟩ := a0.numeric.query p0.live.1 y.gate y.supply l
  have q := a0.numeric.early.q j.pos l
  have g := b.parent _ j.cut j.pos
  refine ⟨⟨j,z,?_,?_,?_⟩,?_⟩
  · intro i h e
    exact (y.points i (a0.numeric.inOld b h) e).trans (a0.positions i h)
  · intro i h e p
    have k0 := (a0.numeric.node b h).hot h
    have r := y.graphs i (a0.numeric.inOld b h) e (k0.mp p)
    have d0 := (zero_bound _ _).trans_lt (p0.live.1.link _ h p).pLt
    erw [a0.numeric.early.e d0 (b.below h),a0.relays i h p] at r
    exact r
  · intro z'
    have x := y.limited z'
    erw [q,a0.relays _ g.left (z.pending.mp z')] at x
    exact x
  have e := q0.earlier
  unfold cutAt cutSlot at e
  erw [a0.positions _ j.cut,←(a0.numeric.node b j.cut).slot j.cut] at e
  exact e

omit a0 p0 in
theorem on_root (l : L=N) : Cert v G θ (pos s N) (natObj D (Arith.Moves.slot A (sheet s) N)) u := by
  have e := q0.earlier
  unfold cutAt cutSlot at e
  erw [l] at e
  exact e

end Joined
#print axioms Joined.old

end GapStudy.ThreeSort.Local.Obj.Lab
