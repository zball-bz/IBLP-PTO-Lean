import PanelFlight.Advance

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
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


/-! The data supplied by one challenge to a red attachment. -/
structure Expanded (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D)
    (θ ψ : Query) (d : Obj D) (R k : M.N) (w c β h : Obj D) : Prop where
  entry : RedLift t v G θ ψ d R c β h
  passage : Passage t v d k w
  numeric : Growth (digits D t) (sheet d) R k (sheet w)
  win : Cert v G θ c (exitSlot t d R) w

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem RedLift.expand (a : RedLift t v G θ ψ d R c β h)
    (H : Gauge W K P G) (r : Insert t d R c h s) (x : Challenge t v G θ s k u)
    (b : Got t v d k u w) (q : Cert v G θ c (exitSlot t d R) w) :
    Expanded t v G θ ψ d R k w c β h := by
  have t := x.boundary.gate
  erw [r.code] at t
  exact ⟨a,b.toPassage,a.lift.receive a.red t b.numeric (b.blue H),q⟩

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

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem read : ReadRow t v d R k w c (Branch.trim (pos d I) h) :=
  ⟨e0.entry.color,e0.passage,e0.numeric.scan⟩

theorem pilot (H : Gauge W K P G) : Pilot t v G θ ψ w (F 0) c Z β h := by
  have e := e0.read
  erw [e0.numeric.scan.actual]
  change Pilot t v G θ ψ w B0 c Z β h
  refine ⟨?_,?_,?_,?_⟩
  · erw [e.same.2.1];exact e.label (H:=H)
  · erw [e.same.2.1];exact e0.entry.map
  · erw [e.same.1,e.same.2.1];exact e0.entry.route
  erw [e.same.2.2]
  exact e0.win

theorem smaller (H : Gauge W K P G) (l : n<T) :
    before (pos w (center A (F n))) Z := by
  have e := e0.numeric
  have p := e.scan
  have y := e.old.work.central.right
  erw [p.actual,←e0.passage.points _ y]
  exact e0.passage.exit.fresh H e0.passage.present (p.center_edge l.le).right
    (p.got.icon y).marked (p.earlier l) ((p.got.icon y).slot.trans e.red)

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem finish_at : pos w (center A (F T))=Z := by
  have e := e0.numeric.scan
  erw [e.actual,e.final_center]
  exact e0.passage.points _ e.work.central.right

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem terminal (q : SequenceAt t w X0 T h s)
    (g : Pilot t v G θ ψ s (F T) i Z β h) :
    RedLift t v G θ ψ s (F T) i β h := by
  have a := e0.numeric
  apply g.whole
  · exact (q.kept.positions _ (a.build.edges T le_rfl).right).trans e0.finish_at
  · erw [q.code,a.scan.actual];exact a.terminal.1
  erw [q.code,a.scan.actual];exact a.last_red

#print axioms terminal
end Expanded

end GapStudy.ThreeSort.Local.Obj.Lab
