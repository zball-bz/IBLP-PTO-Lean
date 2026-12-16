import PanelPlan.Rail

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


/-! Restricting a physical segment to a reachable prefix. No final
centre equation is used for the part which remains open. -/
structure Part (s : ℕ) (X : Diagram) (m : ℕ) (F : ℕ → ℕ) : Prop where
  live : Live A s
  actual : proper X
  base : table s <+: X
  length : X.length=lengthAt s+m
  deck : Deck X (lengthAt s) (tip A s) m F

namespace Part
variable (f : Part s X m F)
local notation "Y" => encode X
local notation "R" => laterRow A s Y
local notation "U" => atRow X (lengthAt s)
include f

theorem prev : initial A (raw A s) Y :=
  Ordinary.literal_initial f.live.2.2.canonical (by rw [History.diagram_encode];exact f.base)
theorem count : size A Y=nxt A s+m := by
  rw [size_std,History.diagram_encode,address]
  exact f.length

theorem whole : (table s).length+(m+1)=X.length := by
  rw [f.length,lengthAt];omega

theorem reach : Reach A Y := reach_lit.mpr f.actual

theorem scene : Scene A s Y (m+1) := by
  refine ⟨f.prev,?_,f.reach⟩
  rw [le_std,add_std,size_std,size_std,History.diagram_encode]
  exact f.whole.le

omit f in
theorem line (s : ℕ) (X : Diagram) (i : ℕ) :
    laterRow A s (encode X) i=encode (atRow X (lengthAt s) i) := by
  rw [Ordinary.later_std,Ordinary.readDeck,History.diagram_encode]

theorem start : Start A s (F 0) (F 1) (R 0) := by
  have e := f.deck
  have b := Nat.zero_le m
  rw [line]
  exact (Ordinary.begin_iff f.live.1.stem (e.form _ b)).mpr
    ⟨e.form _ b,e.two,e.first _ b,e.pivot _ b,e.head _ b,e.marks _ b⟩

theorem eq (l : i≤m) :
    pivot A (R i)=F (i+1) ∧ center A (R i)=F (i+2) ∧ minPt A (R i)=F 0 := by
  rw [line,pivot_std,center_std,minPt_std,read_code]
  exact ⟨f.deck.pivot _ l,f.deck.center _ l,f.deck.first _ l⟩

theorem single (v : Arith.Moves.Cell A (R 0) x y z) :
    x=F 0 ∧ y=F 1 ∧ z=tip A s := by
  rw [line,cell_std,read_code] at v
  exact f.deck.single v

theorem neighbor (l : i<m) : Neighbor A (R i) (R (i+1)) (nxt A s+i) := by
  have a := f.deck.next l
  rw [line,line,address]
  exact (Ordinary.next_iff a.form a.next).mpr a

theorem stair (path : Rail s F (m+2)) : Stair A s (F 0) (F 1) m Y := by
  refine ⟨f.prev,?_,f.reach,path.edge _ (by omega),f.start,?_,?_,?_⟩
  · rw [add_std];exact f.count
  · intro i h
    rw [lt_std] at h
    rw [add_std,add_std];exact f.neighbor h
  · intro i h
    rw [le_std] at h
    rw [(f.eq h).1,(f.eq h).2.1]
    exact path.edge (i+1) (Nat.succ_lt_succ (Nat.lt_succ_of_le h))
  exact (f.eq le_rfl).2.1.trans path.top.symm

#print axioms stair
end Part

end
end GapStudy.Chart
