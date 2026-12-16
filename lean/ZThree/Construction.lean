import ZThree.Peak
import PanelFlight.Seat
import PanelRoot.Initial

/-! Interpretation of each derivation with its genuine finite
horizontal budget. The initial tower uses vertical reflection only
for the step out of the first uncountable position. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Arith.Moves
open scoped Arith.Moves
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P : Obj D} {v : Generic W K P} {θ ψ : Query}
    {f : ℕ → Space D} {j : ℕ}

theorem construct [_root_.Countable M.R] [_root_.Countable M.F]
    (E : Arena W K j) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays E.truth H v θ) (z : Answers E.truth v E.G θ ψ)
    (u : v.Enough E.G θ [ψ]) (r : Stations H θ ψ (j+1) f)
    {h a s} (m : Build (digits D E.truth) (j+1) h a s) :
    Peak E.truth v E.G θ (ordinal (f h)) a s := by
  induction m with
  | first =>
    exact first_peak E p z u (r.present 0) (r.high 0) (initial_seat _)
      (tower_solved E p z u (r.present 0) (r.high 0))
  | @long h _ _ _ _ _ b _ ih =>
    exact ih.triple p (r.present h) b (works_long E p z (r.present h) (r.long v h))
  | @«seal» h _ _ _ _ _ i l b ih =>
    exact ih.seal E p z b (r.blue (h:=h) v l)
  | @openRows h _ _ _ _ i l b ih =>
    exact ih.cross E p z b (r.blue (h:=h) v l)

theorem complete_build (j : ℕ) : CompleteBuild j := by
  intro M _ _ D _ W K P E H v θ ψ f _ p z u r h a s b
  exact (construct E p z u r b).good p (r.present h)

#print axioms construct
#print axioms complete_build

theorem build_live (A : Arith.World) {h a s} (b : Build A (j+1) h a s) : Live A s := by
  cases b with
  | first =>
    have d := initial_seat A
    exact (d.stair.silent d.live d.cold).ready
  | long _ _ b _ => exact b.silent.ready
  | «seal» _ _ _ b => exact (b.stair.silent b.live b.cold).ready
  | openRows _ _ _ b => exact (b.index le_rfl).2.2.ready

theorem child_reading {X : IBLP.Diagram}
    (h : ∀ A : Arith.World, ∃ h a s, Build A (j+1) h a s ∧
      initial A (Arith.diagram A X) (raw A s)) : History.CountableSemantic (j+1) X := by
  refine CompleteBuild.child (j:=j) (X:=X) (complete_build j) ?_
  intro A
  obtain ⟨h,a,s,k,t⟩ := h A
  exact ⟨h,a,s,k,build_live A k,t⟩

#print axioms build_live
#print axioms child_reading
end GapStudy.ThreeSort.Local.Obj.Lab
