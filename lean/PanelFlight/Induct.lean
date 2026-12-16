import PanelFlight.Stage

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


/-! The induction uses the model's supported numerical predicates.
The bounds for the varying pilot and its chart are part of that
predicate. -/
variable [_root_.Countable M.R] [_root_.Countable M.F]
open Terms
theorem stage_induct (H : Gauge W K P G) [Reports H ψ]
    (wd : W.has d) (wg : W.has γ) (wb : W.has β) (wh : W.has h)
    (f : AtStage t v G θ ψ d V γ β h (0 : (A).N))
    (p : ∀ i : (A).N, i<m → AtStage t v G θ ψ d V γ β h i →
      AtStage t v G θ ψ d V γ β h (i+1)) : AtStage t v G θ ψ d V γ β h m := by
  let U := (((((Obj D × Obj D) × Obj D) × Obj D) × Obj D) × Obj D)
  let Q := fun (v : Generic W K P) (θ : Query) (u : U) (i : (A).N) =>
    i≤digit u.2 → AtStage t v G θ ψ u.1.1.1.1.1 (digit u.1.1.1.1.2) u.1.1.1.2 u.1.1.2 u.1.2 i
  have w := ((((Active.one wd).extra (Scope.down H.numbers.omega (nat_mem D V))).extra wg).extra wb).extra wh
  have z := w.extra (Scope.down H.numbers.omega (nat_mem D m))
  have s := number_rule t (H:=H) (Q:=Q) (v:=v) (φ:=θ) z (by unfold Q;row_form)
  dsimp only [Q] at s
  erw [digit_num D V,digit_num D m] at s
  refine s ?_ m le_rfl
  intro i ih l
  rcases zero_or_next i with rfl|⟨j,rfl⟩
  · exact f
  erw [←Arith.Moves.add_one] at l ⊢
  have b := Arith.Moves.succ_le.mp l
  exact p j b (ih _ (succ_gt j) b.le)

#print axioms stage_induct

end GapStudy.ThreeSort.Local.Obj.Lab
