import PanelFlight.Family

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

variable [_root_.Countable M.R] [_root_.Countable M.F]


/-! Construction of the terminal winning prefix only uses the
outer induction hypothesis at strictly smaller right endpoints.
The last member is kept in the same invariant. -/
theorem Expanded.finish {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G} [Reports H ψ]
    (e0 : Expanded t v E.G θ ψ d R k w c β h)
    (p : Plays t H v θ) (b : Answers t v E.G θ ψ) (wb : W.has β)
    (sm : Smaller t v E.G θ ψ β) :
    ∃ y, W.has y ∧ Paint t v y ∧
      SequenceAt t w (familyTable A k (sheet d)) (countNew A k (sheet d)+1) h y ∧
      Growing t v E.G θ ψ β y := by
  obtain ⟨i,s,f,g⟩ := last_stage E p b wb e0.numeric.build (e0.pilot H)
    (fun _ l => e0.smaller H l) sm
  have a := e0.terminal f g
  obtain ⟨y,wy,o,r⟩ := a.attach p wb g.pay
  have z := g.pay.paint p (Scope.lower wb g.bound)
  refine ⟨y,wy,o,?_,growing_iff.mpr ⟨_,_,_,_,g.pay,a,r⟩⟩
  refine f.next e0.passage.exit.base z.base (e0.numeric.build.edges _ le_rfl) g.map ?_
  erw [f.kept.positions _ (e0.numeric.build.edges _ le_rfl).right,e0.finish_at,
    e0.entry.route.root.base.trim_self]
  exact r

#print axioms Expanded.finish

end GapStudy.ThreeSort.Local.Obj.Lab
