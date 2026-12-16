import PanelCell.Decode

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open IBLP IBLP.WF030 Encodable Ordinary
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

abbrev baseRow (A : World) (k s : A.N) := rowAt A k (nxt A s) 0
abbrev countNew (A : World) (k s : A.N) := len A (pad A k (nxt A s))
theorem baseRow_def : DefBinary baseRow := fun _ _ _ a b => rowAt_def a (nxt_def b) zero_def
theorem countNew_def : DefBinary countNew := fun _ _ _ a b => len_def (pad_def a (nxt_def b))

theorem actual {k s r t j : ℕ} (d : Scan genuine s r k t)
    (l : j≤((blockAt k).pad (lengthAt s)).length) :
    rowAt genuine k (nxt genuine s) j=encode ((blockAt k).rowAt (lengthAt s) j) := by
  rw [nxt_std]
  have a := scanData d
  exact rowAt_std d.got.verified a.lo a.hi l

theorem actual_base {k s r t : ℕ} (d : Scan genuine s r k t) :
    baseRow genuine k s=encode ((blockAt k).rowAt (lengthAt s) 0) := actual d (Nat.zero_le _)

theorem first_facts (A : World) : ∀ k s r t, Scan A s r k t →
    Literal A (baseRow A k s) ∧ Large A (baseRow A k s) ∧
    father A (baseRow A k s)=father A (full A k (nxt A s)) ∧
    (∀ x y b, Cell A (baseRow A k s) x y b ↔ Cell A (full A k (nxt A s)) x y b) ∧
    marks A (baseRow A k s)=marks A (full A k (nxt A s)) := by
  apply Arith.transfer (P:=fun A => ∀ k s r t, Scan A s r k t →
    Literal A (baseRow A k s) ∧ Large A (baseRow A k s) ∧
    father A (baseRow A k s)=father A (full A k (nxt A s)) ∧
    (∀ x y b, Cell A (baseRow A k s) x y b ↔ Cell A (full A k (nxt A s)) x y b) ∧
    marks A (baseRow A k s)=marks A (full A k (nxt A s)))
  · route_form
  intro k s r t d
  have f := full_family d
  have u := f.baseShape
  rw [actual_base d,full_std,nxt_std]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Literal,writeLine_std,read_code]
  · rw [Large,lt_std,period_std,read_code,le_std,add_std,count_std,read_code]
    exact ⟨u.large,u.size⟩
  · rw [father_std,father_std,read_code,read_code];exact f.father
  · intro x y b
    rw [cell_std,cell_std,read_code,read_code];exact f.baseCell
  rw [marks_std,marks_std,read_code,read_code]
  apply congrArg encode
  rw [Block.rowAt,nativeMarks _ _ (Nat.zero_le _),List.range'_zero,List.append_nil]


theorem column_data (A : World) : ∀ k s r t j, Scan A s r k t → j≤countNew A k s →
    Literal A (rowAt A k (nxt A s) j) ∧ Large A (rowAt A k (nxt A s) j) ∧
    pivot A (rowAt A k (nxt A s) j)=part A k s t (center A r) j ∧
    center A (rowAt A k (nxt A s) j)=part A k s t (center A r) (j+1) ∧
    minPt A (rowAt A k (nxt A s) j)=φ A k (minPt A r) ∧
    head A (rowAt A k (nxt A s) j)=φ A k (head A r) := by
  apply Arith.transfer (P:=fun A => ∀ k s r t j, Scan A s r k t → j≤countNew A k s →
    Literal A (rowAt A k (nxt A s) j) ∧ Large A (rowAt A k (nxt A s) j) ∧
    pivot A (rowAt A k (nxt A s) j)=part A k s t (center A r) j ∧
    center A (rowAt A k (nxt A s) j)=part A k s t (center A r) (j+1) ∧
    minPt A (rowAt A k (nxt A s) j)=φ A k (minPt A r) ∧
    head A (rowAt A k (nxt A s) j)=φ A k (head A r))
  · route_form
  intro k s r t j d h
  rw [le_std,countNew,len_std,pad_std,nxt_std,read_nums] at h
  have w := matched d
  have f := full_family d
  have l := f.rowForm h
  have e := d.work.central.qeq
  rw [center_std,pivot_std] at e
  rw [actual d h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Literal,writeLine_std,read_code]
  · rw [Large,lt_std,period_std,read_code,le_std,add_std,count_std,read_code]
    exact ⟨l.large,l.size⟩
  · rw [pivot_std,read_code,part_std,center_std,e]
    have a := f.pivotAt h
    rw [w.pivot,w.center] at a
    rw [←central_pad d]
    exact a
  · rw [center_std,read_code,add_std,part_std,center_std,e]
    have a := f.centerAt h
    rw [w.pivot,w.center] at a
    rw [←central_pad d]
    exact a
  · rw [minPt_std,read_code,φ_std,minPt_std]
    exact (f.minAt h).trans w.first
  rw [head_std,read_code,φ_std,head_std]
  exact (f.headAt h).trans w.head


theorem prefix_cons {α : Type} (L : List α) (a : α) (r : List α) : L++[a] <+: L++a::r :=
  ⟨r,by rw [List.append_assoc];rfl⟩

theorem base_prefix_std {k s r t : ℕ} (d : Scan genuine s r k t) :
    History.diagram (raw genuine t)++[readLine (baseRow genuine k s)] <+:
      (blockAt k).done (lengthAt s) := by
  have p := scanData d
  rw [output d.got,actual_base d,read_code,
    p.split p.lo,Block.groupEq,familyAll]
  rw [List.range_succ_eq_map,List.map_cons]
  exact prefix_cons _ _ _

theorem first_prefix (A : World) : ∀ k s r t, Scan A s r k t →
    initial A (pile A t (baseRow A k s)) (done A k (nxt A s)) := by
  apply Arith.transfer (P:=fun A => ∀ k s r t, Scan A s r k t →
    initial A (pile A t (baseRow A k s)) (done A k (nxt A s)))
  · route_form
  intro k s r t d
  rw [initial,pile,take_std,size_std,append_std,nxt_std,done_std,History.diagram_encode,History.diagram_encode]
  exact congrArg encode (List.prefix_iff_eq_take.mp (base_prefix_std d)).symm


theorem Scan.first_form (d : Scan A s r k t) : Form A t (baseRow A k s) := by
  have b := first_facts _ _ _ _ _ d
  have h := d.got.verified.done d.got.cap d.room
  have t0 := reach_take _ _ (size A (pile A t (baseRow A k s))) h
  have e := first_prefix _ _ _ _ _ d
  exact ⟨b.1,Eq.mp (congrArg (Reach A) e) t0,b.2.1⟩

#print axioms column_data
#print axioms Scan.first_form

end
end GapStudy.ThreeSort.Local.Arith.Moves

