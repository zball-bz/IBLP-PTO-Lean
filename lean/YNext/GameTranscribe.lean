import YNext.GameTables

/-! Transfer only the numerical geometry of each fixed stage.
The indicated external stage number remains standard. -/
namespace YNext.Inside.Tables
open GapStudy GapStudy.ThreeSort.Local GapStudy.ThreeSort.Local.Arith
open GapStudy.ThreeSort.Local.Arith.Moves
open IBLP IBLP.Shift Encodable
open scoped Classical Arith.Moves
noncomputable section
variable {X : Diagram} {i j u v : ℕ} {L : List ℕ}


theorem stairs (A : World) (d : ℕ) :
    ∀ s, Live A s → raw A s=Arith.diagram A (level d) →
      tip A s=Arith.size A (raw A s) → edge A s 0 1 →
      Stair A s 0 1 (number A (betweenPts d).length) (Arith.diagram A (landing d)) := by
  apply Arith.transfer (P:=fun A => ∀ s, Live A s → raw A s=Arith.diagram A (level d) →
      tip A s=Arith.size A (raw A s) → edge A s 0 1 →
      Stair A s 0 1 (number A (betweenPts d).length) (Arith.diagram A (landing d)))
  · unfold Arith.diagram
    route_form
  intro s v t y u
  rw [diagram_std] at t
  rw [number_std,diagram_std]
  exact full_stair s d v t y u

def nextCode (A : World) (d : ℕ) :=
  let x := Arith.diagram A (level d)
  let y := Arith.diagram A (landing d)
  append A y (three A (Arith.size A x) (Arith.size A x+1) (Arith.size A y+1))

theorem next_code (A : World) (d : ℕ) :
    nextCode A d=Arith.diagram A (level (d+1)) ∧ Reach A (Arith.diagram A (level (d+1))) := by
  apply Arith.transfer (P:=fun A =>
    nextCode A d=Arith.diagram A (level (d+1)) ∧ Reach A (Arith.diagram A (level (d+1))))
  · simp only [nextCode,Arith.diagram]
    route_form
  rw [nextCode,diagram_std,diagram_std,append_std,three_std,add_std,add_std,size_std,size_std,
    History.diagram_encode,History.diagram_encode,read_code,diagram_std,reach_lit]
  exact ⟨congrArg encode (next d).symm,proper_level _⟩

theorem initial_code (A : World) :
    append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1))=Arith.diagram A (level 0) := by
  apply Arith.transfer (P:=fun A =>
    append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1))=Arith.diagram A (level 0))
  · unfold EmptyCode Arith.diagram
    route_form
  rw [EmptyCode,diagram_std,diagram_std,append_std,append_std,two_std,three_std,
    History.diagram_encode,History.diagram_encode,read_code,read_code,add_std]
  rfl

#print axioms stairs
#print axioms next_code
end
end YNext.Inside.Tables
