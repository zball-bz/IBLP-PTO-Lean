import PanelFlight.Induct
import PanelGrow.Reply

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


local notation "F" => laterRow A (sheet d) V

/-- One member, with a new graph precisely at its centre. -/
theorem stage_next {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays t H v θ) (b : Answers t v E.G θ ψ) (wb : W.has β) (wd : Board t d)
    (f : Flight A (sheet d) V m) (n0 : n<m)
    (l : before (pos d (center A (F n))) γ) (sm : Smaller t v E.G θ ψ β)
    (a0 : AtStage t v E.G θ ψ d V γ β h n) :
    AtStage t v E.G θ ψ d V γ β h (n+1) := by
  obtain ⟨c,s,e,r⟩ := at_stage_iff.mp a0
  have a : Liftable A (sheet s) (F n) := by erw [e.code];exact f.step_live n0
  have u := f.edges n n0.le
  have z := r.pay.paint p (Scope.lower wb r.bound)
  obtain ⟨i,w,k,y,m⟩ := r.move E p b wb a
    (by erw [e.kept.positions _ u.right];exact l) sm
  have d' := e.next wd z.base u r.map m
  refine at_stage_iff.mpr ⟨i,w,d',r.advance p wb ?_ ?_ k y m⟩
  · erw [e.address wd]
    exact f.step _ n0
  erw [d'.code]
  exact (f.stage (Arith.Moves.succ_le.mpr n0)).2

theorem last_stage {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays t H v θ) (b : Answers t v E.G θ ψ) (wb : W.has β)
    (f : Flight A (sheet d) V m) (a0 : Pilot t v E.G θ ψ d (F 0) c γ β h)
    (l : ∀ n, n<m → before (pos d (center A (F n))) γ) (sm : Smaller t v E.G θ ψ β) :
    ∃ i s, SequenceAt t d V m h s ∧ Pilot t v E.G θ ψ s (F m) i γ β h := by
  have y := a0.route.root.base
  have m := Scope.lower wb a0.bound
  apply at_stage_iff.mp
  exact stage_induct H (a0.pay.owned H m) (Scope.lower wb y.gap) wb (Scope.lower wb y.graph)
    (at_stage_iff.mpr ⟨_,_,SequenceAt.first,a0⟩)
    (fun _ h => stage_next E p b wb (a0.pay.paint p m).base f h (l _ h) sm)

theorem stage_good {q : ℕ} (E : Arena W K q) {H : Gauge W K P E.G} [Reports H ψ]
    (p : Plays t H v θ) (b : Answers t v E.G θ ψ) (wb : W.has β)
    (f : Flight A (sheet d) V m) (a0 : Pilot t v E.G θ ψ d (F 0) c γ β h)
    (l : ∀ n, n<m → before (pos d (center A (F n))) γ) (sm : Smaller t v E.G θ ψ β)
    (length : Arith.size A (raw A (sheet d))+(m+1)=Arith.size A V) : E.good V := by
  obtain ⟨i,s,e,a⟩ := last_stage E p b wb f a0 l sm
  have w := Scope.lower wb a.bound
  have k := (a.flow (a.pay.paint p w)).single E p b w a.pay
  erw [e.code] at k
  unfold series at k
  have y := scene_closed f.scene length
  erw [chain_line f.live.2.2.canonical] at y
  exact y ▸ (show E.good (pile A (Arith.Moves.chain A (sheet d) V m) (F m)) from k)

#print axioms stage_good

end GapStudy.ThreeSort.Local.Obj.Lab
