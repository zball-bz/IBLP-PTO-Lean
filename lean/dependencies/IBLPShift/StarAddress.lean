import IBLPShift.Plain

/-!
# A proposed iBLP address for Y(1,3,4,2,5,8,10,4,9,14,17,10)

Only the iBLP assertions are made here. The numbers of the displayed
rows refer to SmileLee's 2026-09-05 correspondence sheet, Sheet1.
The proposed Q itself is absent there.
-/
namespace IBLP.Shift.Star
open WF030
def shortBase : Diagram := four ++
  [⟨3,[0,1,2,4,5],[]⟩,⟨4,[0,1,2,3,4,5,6],[5]⟩,
   ⟨4,[0,1,2,3,4,5,6,7],[5,6]⟩,⟨3,[0,1,2,5,8],[]⟩]
def row1520 : Diagram := shortBase ++ [⟨1,[4,9],[]⟩]
def row1517 : Diagram := shortBase ++ [⟨1,[2,3,9],[]⟩]
def firstTen : Diagram := shortBase ++
  [⟨3,[0,1,2,3,9],[]⟩,⟨3,[0,1,2,3,9,10],[9]⟩]

def six (b : ℕ) : Diagram := [
  ⟨1,[3,9,b+1],[]⟩,
  ⟨3,[0,1,2,b+1,b+2],[]⟩,
  ⟨4,[0,1,2,3,b+1,b+2,b+3],[b+2]⟩,
  ⟨5,[0,1,2,3,9,b+1,b+2,b+3,b+4],[b+2,b+3]⟩,
  ⟨5,[0,1,2,3,9,b+1,b+2,b+3,b+4,b+5],[b+2,b+3,b+4]⟩,
  ⟨3,[0,1,2,b+2,b+6],[]⟩]
def row1514 : Diagram := firstTen ++ six 10
def row1515 : Diagram := row1514 ++ [⟨1,[3,9,17],[]⟩]
def row1516 : Diagram := row1514 ++ [⟨4,[0,1,2,3,12,16,17],[16]⟩]

def close (p : ℕ) : Diagram := row1514 ++ [⟨1,[p,17],[]⟩]
def Q := close 11
def address : List ℕ := [2,2,2,0,0] ++ List.replicate 8 1 ++ [2] ++ List.replicate 7 1

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem base_op : run op IBLP.B [2,1] = shortBase := by cbv
theorem first : run op IBLP.B ([2,2,0,0] ++ List.replicate 7 1) = row1520 := by cbv
theorem turn : op row1520 1 = row1517 := by cbv
theorem fork : op row1517 2 = row1516 := by cbv
theorem second : run op row1516 (List.replicate 7 1) = Q := by cbv
theorem reduce : op Q 1 = row1515 := by cbv
theorem dropped : op Q 0 = row1514 := rfl

theorem address_eq : fromLimit 0 address = Q := by
  have h := first
  unfold run at h
  change List.foldl op IBLP.B
    (([2,2,0,0] ++ List.replicate 7 1) ++ (1::2::List.replicate 7 1)) = _
  rw [List.foldl_append,h,List.foldl_cons,turn,List.foldl_cons,fork]
  exact second

theorem path : Path IBLP.D Q := by
  rw [← address_eq]
  exact below_run Path.belowB
    ([2,2,0,0] ++ List.replicate 8 1 ++ [2] ++ List.replicate 7 1)

theorem test_all : ((List.range 17).filter (fun p =>
    decide (0<p) && decide (op (close p) 1 = row1515))) = [11] := by cbv

theorem unique {p : ℕ} (pos : 0<p) (lt : p<17) :
    op (close p) 1 = row1515 ↔ p = 11 := by
  have e := congrArg (fun l => p ∈ l) test_all
  simpa [pos,lt] using Iff.of_eq e

theorem strict : R row1515 < R Q ∧ R Q < R row1516 := by
  have st := sound030.ofPath path
  constructor
  · exact step_lt st ⟨by decide,1,reduce.symm⟩
  · have p : Path IBLP.D row1516 := by
      have g := below_run Path.belowB ([2,2,0,0] ++ List.replicate 7 1)
      rw [first] at g
      rw [← fork,← turn]
      exact below_run g [1,2]
    have u := sound030.ofPath p
    have h : Path row1516 Q := u.paths.mp ⟨_,second⟩
    exact des_lt u ((pathCases h).resolve_left (by decide))

#print axioms address_eq
#print axioms unique
#print axioms strict
end IBLP.Shift.Star
