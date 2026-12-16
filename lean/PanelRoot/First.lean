import PanelRoot.Build

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section
open IBLP

/-! The first stair, read in an arbitrary arithmetical world
from the unchanged literal 030 diagram. -/
theorem firstThree_def {Γ : Context} : Term Γ (fun A _ => firstThree A) := Term.numeral _

theorem foundation (A : World) : ∀ s, Live A s →
    raw A s=append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1)) →
    tip A s=1+1 → edge A s 0 1 → edge A s 1 (tip A s) →
    Stair A s 0 1 0 (firstThree A) := by
  apply Arith.transfer (P:=fun A => ∀ s, Live A s →
    raw A s=append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1)) →
    tip A s=1+1 → edge A s 0 1 → edge A s 1 (tip A s) →
    Stair A s 0 1 0 (firstThree A))
  · route_form
  intro s w e p l r
  have a := w.1.stem
  have i := (Ordinary.edge_frame a ..).mp l
  have j := (Ordinary.edge_frame a ..).mp r
  have y := IBLP.WF030.quad.stair i (.single j)
  apply Ordinary.project w.2.2.canonical y
  · rw [EmptyCode,diagram_std,two_std,add_std,three_std,append_std,append_std,
      History.diagram_encode,History.diagram_encode,read_code,read_code] at e
    rw [firstThree,diagram_std,History.diagram_encode]
    unfold IBLP.WF030.deck IBLP.WF030.packRows
    simp only [IBLP.WF030.Board.nxt,Ordinary.frame]
    rw [add_std] at p
    rw [e,History.diagram_encode,p]
    simp only [List.length_nil,List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,IBLP.nativeEmpty]
    rfl
  rw [firstThree,diagram_std,reach_lit]
  have k : proper IBLP.B := ⟨0,by rw [takeB];exact Path.here _⟩
  exact k.prefix ⟨IBLP.B.drop 3,rfl⟩

#print axioms foundation

end
end GapStudy.ThreeSort.Local.Arith.Moves
