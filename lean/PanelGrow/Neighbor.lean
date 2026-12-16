import PanelGrow.Next

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable IBLP IBLP.WF030
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

namespace Ordinary
variable {r u : Line} {n : ℕ}
theorem next_projection (q : IBLP.WF030.NextRow r u n) :
    NextRow genuine (encode r) (encode u) n := by
  have d := q.next
  rw [NextRow_iff,Literal,writeLine_std,read_code,Large,lt_std,le_std,
    period_std,count_std,add_std,pivot_std,center_std,minPt_std,minPt_std,
    head_std,head_std,father_std,read_code,read_code]
  refine ⟨rfl,⟨d.large,d.size⟩,q.pivot,q.minPt,q.first,q.last,?_,?_⟩
  · intro i;rw [tagged_std,tagged_std,read_code,read_code,q.marks,List.mem_append,List.mem_singleton]
  intro x y z
  rw [pivot_std,cell_std,cell_std,read_code,read_code]
  exact q.cells
end Ordinary

open Ordinary in
theorem neighbor (A : World) : ∀ s r k t i, Scan A s r k t → i<countNew A k s →
    NextRow A (rowAt A k (nxt A s) i) (rowAt A k (nxt A s) (i+1)) (nxt A t+i) := by
  apply Arith.transfer (P:=fun A => ∀ s r k t i, Scan A s r k t → i<countNew A k s →
    NextRow A (rowAt A k (nxt A s) i) (rowAt A k (nxt A s) (i+1)) (nxt A t+i))
  · route_form
  intro s r k t i d l
  have e := d.got.endLine
  rw [φ_std,nxt_std s] at e
  rw [lt_std,countNew,len_std,pad_std,nxt_std,read_nums] at l
  have h := full_family d
  rw [add_std,add_std,actual d (Nat.le_of_lt l),e]
  erw [actual d (Nat.succ_le_of_lt l)]
  exact next_projection (h.neighbor (Nat.succ_le_of_lt l))

#print axioms neighbor

end
end GapStudy.ThreeSort.Local.Arith.Moves
