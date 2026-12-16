import IBLPShift.Epsilon

/-! The first point above 02 obtained by arithmetic uniformization,
with the operations evaluated in the kernel. -/
namespace IBLP.Shift
open WF030 OneY.PairPTO Ordinal

def ones (n : Nat) := run op IBLP.D (List.replicate n 1)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
theorem from01 : fromLimit 0 [1]=four := by decide +kernel
theorem from02 : fromLimit 0 [2]=IBLP.B := by decide +kernel
theorem at_e0 : run op IBLP.B (List.replicate 8 1)=after four := by cbv
theorem at_e1 : ones 12=after IBLP.B := by cbv

theorem below_run {X : Diagram} (h : Path IBLP.D X) (u : List Nat) :
    Path IBLP.D (run op X u) := by
  exact h.trans ((sound030.ofPath h).paths.mp ⟨u,rfl⟩)

theorem e0_actual : Path IBLP.D (after four) :=
  at_e0 ▸ below_run Path.belowB (List.replicate 8 1)

theorem e1_actual : Path IBLP.D (after IBLP.B) :=
  at_e1 ▸ below_run (.here _) (List.replicate 12 1)

theorem at01_rank : R (run op IBLP.B (List.replicate 8 1))=epsilonAbove (R four) := by
  rw [at_e0,after_eq (by decide) e0_actual]

theorem at02_rank : R (ones 12)=epsilonAbove (R IBLP.B) := by
  rw [at_e1,after_eq (by decide) e1_actual]

theorem position :
    R (fromLimit 0 ([3,0]++List.replicate 12 1)) =
    epsilonAbove (R (fromLimit 0 [2])) := by
  rw [from02]
  exact at02_rank

theorem at02_standard :
    @type _ (priorTo (ones 12)) (order_below (below_run (.here _) _)) =
      epsilonAbove (@type _ (priorTo IBLP.B) (order_below Path.belowB)) := by
  unfold ones
  rw [strict_rank (below_run (.here _) (List.replicate 12 1)),strict_rank Path.belowB]
  exact at02_rank

#print axioms at_e1
#print axioms at02_standard
#print axioms position
end IBLP.Shift
