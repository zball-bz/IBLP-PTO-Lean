import PanelPlan.Cycle
import PanelRoot.Transfer

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Every genuine target child is covered at its stated external
grade. The whole construction is then read at numeral arguments
in each arithmetical world. No induction on nonstandard diagrams
is used in the choice of the finite derivation. -/

theorem root (j u : ℕ) :
    ∃ h a s, Build genuine (j+1) h a s ∧
      IBLP.op (IBLP.op IBLP.D (j+2)) u <+: History.diagram (raw genuine s) := by
  obtain ⟨h,s,b,e,_⟩ := Chart.cycle j (u+1) |>.found
  refine ⟨_,_,_,b,?_⟩
  have l := (IBLP.WF030.sound030.ofPath (IBLP.Shift.TR.seed_path j)).nested
    (show u≤u+2 by omega)
  rw [IBLP.Shift.expand_op (Station.Seed.rolls j).pos] at l
  change IBLP.op (IBLP.Shift.TR.seed j) u <+: Chart.table s
  rw [e]
  exact l

theorem family (A : World) (j u : ℕ) :
    ∃ h a s, Build A (j+1) h a s ∧
      initial A (Arith.diagram A (IBLP.op (IBLP.op IBLP.D (j+2)) u)) (raw A s) :=
  transport_family root A j u

#print axioms root
#print axioms family

end
end GapStudy.ThreeSort.Local.Arith.Moves
