import PanelCell.Language

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem standard_cells (A : World) : ∀ s r, Form A s r →
    Cell A r (minPt A r) (atN A r 1) (head A r) ∧
    Cell A r (atN A r (count A r-(1+1))) (pivot A r) (father A r) ∧
    minPt A r<pivot A r ∧ pivot A r<head A r ∧
    center A r<nxt A s ∧ center A r≤head A r ∧
    atN A r (count A r-1)=pivot A r ∧ atN A r 0=minPt A r := by
  apply Arith.transfer (P:=fun A => ∀ s r, Form A s r →
    Cell A r (minPt A r) (atN A r 1) (head A r) ∧
    Cell A r (atN A r (count A r-(1+1))) (pivot A r) (father A r) ∧
    minPt A r<pivot A r ∧ pivot A r<head A r ∧
    center A r<nxt A s ∧ center A r≤head A r ∧
    atN A r (count A r-1)=pivot A r ∧ atN A r 0=minPt A r)
  · route_form
  intro s r h
  have g := h.standard
  rw [cell_std,cell_std,lt_std,lt_std,lt_std,le_std,minPt_std,atN_std,atN_std,
    head_std,pivot_std,center_std,father_std,sub_std,count_std,add_std,
    nxt_std,atN_std,sub_std,atN_std]
  exact ⟨g.start,g.stop,g.lt,g.pivotHead,g.centerLt,g.centerLe,rfl,rfl⟩

theorem cell_data (A : World) : ∀ s r x y b, Form A s r → Cell A r x y b →
    minPt A r≤x ∧ x<y ∧ y≤pivot A r ∧ head A r≤b ∧ b<nxt A s ∧
    CanSend A r x ∧ mate A s r x=b := by
  apply Arith.transfer (P:=fun A => ∀ s r x y b, Form A s r → Cell A r x y b →
    minPt A r≤x ∧ x<y ∧ y≤pivot A r ∧ head A r≤b ∧ b<nxt A s ∧
    CanSend A r x ∧ mate A s r x=b)
  · route_form
  intro s r x y b h d
  rw [cell_std] at d
  have f := h.standard.toShape
  have t : CanSend genuine r x := by
    have z := h.1
    rw [Literal,writeLine_std] at z
    have m := (canSend_std (readLine r) x).mpr
      (f.domain (List.mem_of_mem_take (d.left f)))
    rwa [z] at m
  rw [le_std,lt_std,le_std,le_std,lt_std,head_std,pivot_std,minPt_std,nxt_std,mate_std]
  exact ⟨d.atLeast f,d.lt f,d.le f,d.headLe f,d.old f,t,d.mate f⟩

theorem all_points (A : World) : ∀ s r i, Form A s r → mentions A r i → i<nxt A s →
    i=pivot A r ∨ i=center A r ∨ (∃ y z, Cell A r i y z) ∨ (∃ x y, Cell A r x y i) := by
  apply Arith.transfer (P:=fun A => ∀ s r i, Form A s r → mentions A r i → i<nxt A s →
    i=pivot A r ∨ i=center A r ∨ (∃ y z, Cell A r i y z) ∨ (∃ x y, Cell A r x y i))
  · route_form
  intro s r i h m l
  rw [mentions_std] at m
  rw [lt_std,nxt_std] at l
  rw [pivot_std,center_std]
  have a := h.standard
  rw [a.splitPoints a.large,a.leftEq,a.rightEq] at m
  simp only [List.mem_append,List.mem_map,List.mem_range] at m
  rcases m with (⟨j,b,rfl⟩|q)|⟨j,b,rfl⟩
  · rcases (Nat.le_pred_of_lt b).eq_or_lt with eq|lt
    · exact .inl (congrArg _ eq)
    right;right;left
    refine ⟨_,_,(cell_std ..).mpr (IBLP.WF030.Cell.atIndex (i:=j) ?_)⟩
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt) (Nat.pred_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt b)))
  · exact .inr (.inl (a.partsOf a.large q).1)
  have t := Nat.le_pred_of_lt b
  have k : j < (readLine r).count.pred := by
    refine lt_of_le_of_ne t ?_
    intro e
    rw [e, Nat.pred_eq_sub_one, a.dstEnd] at l
    exact l.false
  right;right;right
  exact ⟨_,_,(cell_std ..).mpr (IBLP.WF030.Cell.atIndex (i:=j)
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt k) (Nat.pred_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt b)))))⟩


namespace Form
variable (d : Form A s r)
include d
theorem first : Cell A r (minPt A r) (atN A r 1) (head A r) := (standard_cells _ _ _ d).1
theorem last : Cell A r (atN A r (count A r-(1+1))) (pivot A r) (father A r) :=
  (standard_cells _ _ _ d).2.1
theorem lt : minPt A r<pivot A r := (standard_cells _ _ _ d).2.2.1
theorem far : pivot A r<head A r := (standard_cells _ _ _ d).2.2.2.1
theorem old : center A r<nxt A s := (standard_cells _ _ _ d).2.2.2.2.1
theorem middle : center A r≤head A r := (standard_cells _ _ _ d).2.2.2.2.2.1
theorem back : atN A r (count A r-1)=pivot A r := (standard_cells _ _ _ d).2.2.2.2.2.2.1
theorem origin : atN A r 0=minPt A r := (standard_cells _ _ _ d).2.2.2.2.2.2.2
end Form

#print axioms all_points
#print axioms cell_data

end
end GapStudy.ThreeSort.Local.Arith.Moves
