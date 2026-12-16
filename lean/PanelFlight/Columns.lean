import PanelFlight.Return

namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


/-! Every image and outgoing label at the old tip is a physical
column of the reply. The zero column has the exact old position. -/

namespace Expanded
variable (e0 : Expanded t v G θ ψ d R k w c β h)
local notation "Q" => Arith.Moves.φ A k
local notation "N" => nxt A (sheet d)
local notation "I" => pivot A R
local notation "Y" => center A R
local notation "Z" => pos d Y
local notation "X0" => familyTable A k (sheet d)
local notation "B0" => baseRow A k (sheet d)
local notation "F" => laterRow A (sheet w) X0
local notation "T" => countNew A k (sheet d)
include e0

variable (y : Obj D) (q0 : SequenceAt t w (familyTable (digits D t) k (sheet d))
    (countNew (digits D t) k (sheet d)+1) h y)
include q0
theorem track (l : n≤T) :
    Arith.Moves.on A (sheet y) (Q N+n) ∧
    At h (pos y (side A k N n)) (pos y (Q N+n)) ∧
      (hot A (sheet y) (Q N+n) → J y (Q N+n)=Branch.trim (pos y (side A k N (n+1))) h) := by
  have a := e0.numeric.scan
  have m := q0.points _ (Arith.Moves.lt_succ.mpr l)
  dsimp only at m
  have p := a.center_edge l
  have z := q0.kept.positions _ p.left
  have r := q0.kept.positions _ p.right
  erw [a.actual,a.got.endLine] at m
  erw [(a.steps l).1] at z
  erw [(a.steps l).2] at r
  erw [a.side,a.side,z,r]
  erw [member,(a.steps l).1,(a.steps l).2] at m
  exact m

theorem place : pos y (Q N)=c := by
  have e := e0.numeric.scan
  have m := (e0.track y q0 (zero_bound _ _)).2.1
  erw [add_zero,e.side,part,at_zero,e.work.central.qeq,q0.kept.positions _
    (e.got.icon e.work.cut).marked,e0.passage.points _ e.work.cut] at m
  exact e0.entry.route.root.base.unique m e0.entry.map

theorem columns (ps : Paint t v y) (r : Insert t d R c h s)
    (l : n≤width A k (sheet s) (sheet y) N) :
    ColumnAt t s k y N n := by
  have e := e0.numeric
  have u := e.scan
  have v0 : sheet y=Arith.Moves.result A k (sheet d) (sheet w) := q0.code
  erw [r.code,v0,e.amount] at l
  obtain ⟨a,b,z⟩ := e0.track y q0 l
  have w := u.center_edge l
  have p := e0.passage.exit.actual w.left
  have q := e0.passage.exit.actual w.right
  have c := q0.kept.positions _ w.left
  have d := q0.kept.positions _ w.right
  unfold ColumnAt
  dsimp only
  erw [e0.entry.endGraph r]
  refine ⟨fun _ => ⟨?_,ps.actual a,b⟩,fun i => ⟨?_,z i⟩⟩
  · erw [u.side,←(u.steps l).1,c]
    exact p
  erw [u.side,←(u.steps l).2,d]
  exact q

theorem result (ps : Paint t v y) (r : Insert t d R c h s)
    (x : Challenge t v G θ s k u) (b : Got t v d k u w) : Result t v s k u y := by
  refine b.finish r.joined q0.kept ?_ ps ((e0.place y q0).trans r.place.symm)
    (fun _ _ => e0.columns y q0 ps r)
  have l := x.boundary.gate
  have m := x.boundary.supply
  erw [r.code] at l m
  erw [r.code,q0.code]
  exact e0.numeric.step l m b.low

#print axioms result
end Expanded

end GapStudy.ThreeSort.Local.Obj.Lab

