import PanelStair.Sealed

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

namespace Ordinary
open Encodable IBLP IBLP.WF030

variable {s a u m x i y : ℕ} {r v : Line}

theorem begin_iff (d : Stem genuine s) (c : Complex r (lengthAt s)) :
    Start genuine s a u (encode r) ↔ IBLP.WF030.Start (frame d) a u r := by
  rw [Start_iff,Literal,writeLine_std,read_code,Large,lt_std,period_std,le_std,
    add_std,count_std,minPt_std,pivot_std,head_std,marks_std,read_code,nil,number_std]
  constructor
  · rintro ⟨_,_,h,z,g,l,e⟩
    exact ⟨c,h,z,g,l,encode_injective e⟩
  intro p
  exact ⟨rfl,⟨p.form.large,p.form.size⟩,p.two,p.min,p.piv,p.head,congrArg encode p.ink⟩

theorem next_iff (c : Complex r i) (d : Complex v (i+1)) :
    Neighbor genuine (encode r) (encode v) i ↔ IBLP.WF030.NextRow r v i := by
  rw [Neighbor,marks_std,marks_std,read_code,read_code,extendList_std,read_nums]
  constructor
  · rintro ⟨h,z⟩
    have e := h.pivot_eq
    have f := h.left
    have g := h.first
    have q := h.last
    rw [pivot_std,center_std,read_code,read_code] at e
    rw [minPt_std,minPt_std,read_code,read_code] at f
    rw [head_std,head_std,read_code,read_code] at g
    rw [father_std,read_code] at q
    refine ⟨c,d,e,f,g,q,encode_injective z,?_⟩
    intro x y z
    have t := h.cells x y z
    rwa [cell_std,cell_std,pivot_std,center_std,read_code,read_code] at t
  exact fun p => ⟨next_projection p,congrArg encode p.marks⟩

theorem stair (h : Stem genuine s) (d : Stair genuine s a u m x) :
    IBLP.WF030.Stair (frame h) a u m (readDeck s x) := by
  refine ⟨(edge_frame h ..).mp d.firstEdge,?_,?_,?_,?_⟩
  · have p := d.beginAt
    rw [later_std] at p
    exact (begin_iff h (row_large d (Nat.zero_le _))).mp p
  · intro i l
    have p := d.steps i ((lt_std ..).mpr l)
    rw [add_std,add_std,later_std,later_std,nxt_std] at p
    have c : Complex (readDeck s x (i+1)) (lengthAt s+i+1) := row_large d l
    exact (next_iff (row_large d l.le) c).mp p
  · intro i l
    have z := d.central i ((le_std ..).mpr l)
    rwa [edge_frame h,pivot_std,center_std,later_std,read_code] at z
  have q := d.endAt
  rw [center_std,later_std,read_code] at q
  exact q

theorem read_eq (d : Stair genuine s a u m x) :
    History.diagram x=History.diagram (raw genuine s)++deck (readDeck s x) m := by
  have q := desc d
  have h := initial_std d.prefix0
  apply byLines
  · rw [q,List.length_append,deck_length,lengthAt];omega
  intro i t l
  by_cases p : i≤(History.diagram (raw genuine s)).length
  · exact (lineInitial h p t).trans (lineInitial (List.prefix_append _ _) p t).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show lengthAt s ≤ i from Nat.lt_of_not_ge p)
  rw [List.length_append,deck_length] at l
  have v : j≤m := by unfold lengthAt at l;omega
  exact (deckAt (History.diagram (raw genuine s)) (readDeck s x) v).symm

#print axioms stair
#print axioms read_eq
end Ordinary

end
end GapStudy.ThreeSort.Local.Arith.Moves
