import OneYTruth.Gap.RowRecRows

/-! Add fixed, leading top letters to a word and preserve comparison. -/

namespace OmegaY.PTO.Gap.Thin.RowRec.Padded
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r w : ℕ} {N : Num V} {Γ : Set (X → U)} {Δ : Set (Y → U)}
noncomputable section


/-- All new letters have the same value.  Their only role is to fix
a copy of the old lexicographic order in the larger last row. -/
def pad (H : HeadData V) : ℕ → U → U
  | 0, z => z
  | w+1, z => push H (a H) (pad H w z)

theorem legal_pad {z : U} (w : ℕ) (h : GridFormula.Word V (List.replicate k H.height) z) :
    GridFormula.Word V (List.replicate (k+w) H.height) (pad H w z) := by
  induction w with
  | zero => exact h
  | succ _ ih => exact word_push _ ih

theorem earlier_pad (H : HeadData V) {z t : U} (w : ℕ) (h : GridFormula.Earlier V k z t) :
    GridFormula.Earlier V (k+w) (pad H w z) (pad H w t) := by
  induction w with
  | zero => exact h
  | succ _ ih => exact prior (.inr ⟨rfl,ih⟩)

theorem graph_pad (H : HeadData V) {f : X → U} (w : ℕ) (h : GraphOf V Γ f) :
    GraphOf V Γ (fun x => pad H w (f x)) := by
  induction w with
  | zero => exact h
  | succ w ih =>
    exact push_graph (g:=fun x => pad H w (f x)) (Eval.constAxis (a H)) ih

end
#print axioms earlier_pad
#print axioms graph_pad
end OmegaY.PTO.Gap.Thin.RowRec.Padded
