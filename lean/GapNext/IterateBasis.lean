import GapNext.IterateAlgebra

/-! A finite first-order basis for every exhausted open theory with at least three blocks. -/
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
def list (n : ℕ) : List Formula := root ++ markers ++ other ++
  [Tables.Syntax.finiteAx,Narrow.proof,Syntax.atBlock (n+1) Syntax.eachAx,Syntax.coverAx (n+1)]

variable {n : ℕ} {p : Formula}
theorem pure (e : p∈list n) : p.firstOrder := by
  simp only [list,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with ((u|u)|u)|rfl|rfl|rfl|rfl
  · exact (root_basic (small:=true) u).first
  · exact (marked u).first
  · exact (others u).first
  · exact Tables.Syntax.algebra_first
  · exact Narrow.proof_first
  · exact loose_pure (n:=n+1) (.inr rfl)
  exact Syntax.cover_first _

variable [Nonempty U]
theorem filled (e : ∀ φ∈segment (n+1), Valid V (fun _ => True) φ) :
    Satisfies V (list n) := by
  have q : ∀ φ∈loose (n+1), Valid V (fun _ => True) φ := fun _ l => e _ (.inr l)
  obtain ⟨M,b⟩ := (loose_models _).mp q
  obtain ⟨R,r,_⟩ := Check.in_omega M.toHeadData (n+1+1)
  have h := (Syntax.cover_valid M.toHeadData r).mp (e _ (.inl rfl))
  intro p g
  simp only [list,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with ((u|u)|u)|rfl|rfl|rfl|rfl
  · exact q _ (.inl (.outerBase (.basic (root_basic u))))
  · exact q _ (.inl (.outerBase (marked u)))
  · exact q _ (.inl (others u))
  · exact fun _ _ _ => Tables.Syntax.finite_real.mpr
      (algebra M h (GapStudy.Window.segment_products e))
  · exact fun _ _ _ => (Narrow.proof_real M.inhabited).mpr (Narrow.supplied M b)
  · exact q _ (.inr rfl)
  exact e _ (.inl rfl)

#print axioms filled
end Outer
end GapStudy.GapNext.Iterate
