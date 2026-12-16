import PanelFlight.Columns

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


/-! Closing the growth induction. The right endpoint is reconsidered
only at the terminal member of an answer, which is admitted back
into exactly the same supported invariant. -/

theorem all_growing {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays t H v θ) (b : Answers t v E.G θ ψ) (wb : Workspace v β) :
    Solved t v E.G θ ψ β := by
  refine induction_red H ?_ wb
  intro a w sm
  apply solve_step E p b w
  intro d R c h s _ lift ins _ _ k u l x got pay
  have y := lift.expand H ins l got pay
  obtain ⟨z,wz,pz,r,g⟩ := y.finish E p b w.present sm
  exact ⟨_,wz,y.result z r pz ins l got,g⟩

theorem flight_complete {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays t H v θ) (b : Answers t v E.G θ ψ) (wb : W.has β)
    (f : Flight A (sheet d) V m)
    (a0 : Pilot t v E.G θ ψ d (laterRow A (sheet d) V 0) c γ β h)
    (l : ∀ n, n<m → before (pos d (center A (laterRow A (sheet d) V n))) γ)
    (length : Arith.size A (raw A (sheet d))+(m+1)=Arith.size A V) : E.good V :=
  stage_good E p b wb f a0 l (fun _ _ ws => all_growing E p b ws) length

#print axioms all_growing
#print axioms flight_complete

end GapStudy.ThreeSort.Local.Obj.Lab
