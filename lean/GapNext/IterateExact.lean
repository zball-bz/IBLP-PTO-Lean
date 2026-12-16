import GapNext.IterateBasis

/-! These finitely many sentences recover the whole model class, including arbitrary old separation and replacement. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling


namespace Outer
open Tables

variable {n : ℕ} {φ : Formula} [Nonempty U] (e : Satisfies V (list n))
include e

omit [Nonempty U] in
theorem hold (m : φ∈markers) : Valid V (fun _ => True) φ :=
  e _ (by simp only [list,List.mem_append,m];tauto)

theorem names : Nonempty (Old V) := by
  let u := Classical.arbitrary U
  let sets := fun _ : ℕ => fun _ : U => False
  obtain ⟨w,t⟩ := (Head.name_real 7).mp (hold e
    (by simp [markers]) (fun _ => u) sets (fun _ => trivial))
  exact ⟨w,(Head.shared_real.mp (hold e (by simp [markers]) (fun _ => w)
    sets (fun _ => trivial))) ((t w).mpr rfl)⟩

theorem old : Head.Model (part V) := by
  obtain ⟨_,u⟩ := (Narrow.proof_real (names e)).mp
    (e _ (by simp [list]) (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))
  exact Narrow.head (names e) u

theorem basic (m : Basic true φ) : Valid V (fun _ => True) φ := by
  have r : Satisfies V root := by
    intro p t
    exact e _ (by simp only [list,List.mem_append,t];tauto)
  cases m with
  | sep m h =>
    have a := Tables.Syntax.finite_real.mp (e _ (by simp [list])
      (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))
    exact fun σ ζ _ => (real_select h).mpr (a.separate m σ ζ)
  | _ => exact r _ (by simp [root])

theorem base (m : Base φ) : Valid V (fun _ => True) φ := by
  have a : Satisfies V other := by
    intro p t
    exact e _ (by simp only [list,List.mem_append,t];tauto)
  cases m with
  | outerBase q =>
    cases q with
    | basic h => exact basic e h
    | head h => exact (inside_iff h.first (names e)).mpr (Head.model_iff.mpr (old e) _ h)
    | _ => exact hold e (by simp [markers])
  | _ => exact a _ (by simp [other])

theorem segment_of : ∀ p ∈ segment (n+1), Valid V (fun _ => True) p := by
  rintro p (rfl|h|rfl)
  · exact e _ (by simp [list])
  · exact base e h
  exact e _ (by simp [list])

omit e in
theorem exact : Satisfies V (list n) ↔ ∀ p ∈ segment (n+1), Valid V (fun _ => True) p :=
  ⟨segment_of,filled⟩

#print axioms exact
end Outer
end GapStudy.GapNext.Iterate
