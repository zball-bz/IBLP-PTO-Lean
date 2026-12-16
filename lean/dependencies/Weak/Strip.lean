import TR.Corridor

/-! Exact raw copies AND the scan inside D[2]. The parameter j in
piece j is zero based, the number of triples in strips j is j. -/
namespace IBLP.Shift.Weak
open WF030

def root (j : ℕ) := 3*j+2
def L (a : ℕ) : Line := ⟨1,[a,a+1,a+2],[]⟩
def M (a : ℕ) : Line := ⟨2,[a,a+1,a+2,a+3],[]⟩
def S (a : ℕ) : Line := ⟨3,[a,a+1,a+2,a+3,a+4],[]⟩
def tip (a : ℕ) : Line := ⟨3,[a,a+1,a+2,a+3,a+4,a+5],[a+4]⟩
def piece (j : ℕ) := [L (root j),M (root j),S (root j)]
def strips : ℕ → Diagram
  | 0 => base
  | j+1 => strips j ++ piece j
def raw (j : ℕ) := strips (j+1) ++ [tip (root j)]
abbrev pivotD := TR.seed 0

theorem inc (j : ℕ) : root (j+1)=root j+3 := by unfold root;omega
theorem size (j : ℕ) : (strips j).length=root j+1 := by
  induction j with
  | zero => rfl
  | succ j h => rw [strips,List.length_append,h,inc,show (piece j).length=3 by rfl]

theorem init : pivotD=raw 0 := by cbv
theorem delete : op pivotD 0=op IBLP.D 1 := by cbv

theorem active_raw (j : ℕ) : active (raw j)=tip (root j) := by simp [raw,active]
theorem raw_size (j : ℕ) : (raw j).length=root j+5 := by
  rw [raw,List.length_append,List.length_singleton,size,inc]

theorem advance (j : ℕ) : copy (raw j)=raw (j+1) := by
  let a := root j
  have dl : (raw j).dropLast=strips (j+1) := List.dropLast_concat
  have d : (raw j).drop ((active (raw j)).pivot-1)=piece j++[tip a] := by
    rw [active_raw,show (tip (root j)).pivot-1=root j+1 by rfl,raw,strips,List.append_assoc]
    exact List.drop_left' (size j)
  have f : ∀ k, (tip a).ap (raw j).length (a+k)=a+3+k := by
    intro k
    rw [raw_size]
    change (if a+k<a then _ else if a+2≤a+k then a+k+(a+5-(a+2)) else _) = _
    rw [if_neg (by omega)]
    split
    · omega
    next p =>
      have e : k=0 ∨ k=1 := by omega
      rcases e with rfl|rfl
      · change (tip a).atN (List.idxOf a [a,a+1,a+2,a+3,a+4,a+5]+3)=_
        simp [tip,Line.atN]
      change (tip a).atN (List.idxOf (a+1) [a,a+1,a+2,a+3,a+4,a+5]+3)=_
      simp [tip,Line.atN]
  have ok : survives (raw j) (tip a) (tip a) (a+4)=true := by
    have pr : (tip a).paired (a+4) = a+1 := by
      simp [Line.paired,tip,Line.atN]
    rw [survives,List.find?_eq_none.mpr (by
      intro y mem
      rw [trace,pr] at mem
      have low : a+1<y := chase_pos mem
      exact fun v => (Nat.not_lt_of_ge (show a+2 ≤ y by omega)) (of_decide_eq_true v))]
  have eq : (piece j++[tip a]).map (transfer (raw j) (tip a)) =
      piece (j+1)++[tip (root (j+1))] := by
    have g : (tip a).ap (raw j).length a=a+3 := f 0
    have adv : root (j+1)=a+3 := inc j
    change ([L a,M a,S a]++[tip a]).map _ = _
    unfold tip at g f ok
    simp only [piece,adv,transfer,L,M,S,tip,List.cons_append,List.nil_append,List.map_cons,
      List.map_nil,List.filter_nil,List.filter_cons,ok,ite_true,g,f]
  rw [copy,dl,d,active_raw,eq,raw,strips.eq_2 (j+1),List.append_assoc]

theorem all_copies (j : ℕ) : copies pivotD j=raw j := by
  induction j with
  | zero => exact init
  | succ j h => rw [copies,h,advance]

theorem no_addition (j : ℕ) (X Y : Diagram) (bk : Book) (len : X.length=root j+1) :
    scan (piece j++Y).length X bk (piece j++Y) =
    scan Y.length (X++piece j) (bk++[[],[],[]]) Y := by
  let a := root j
  have l : line (X++[L a]) (a+2) = L a := last_new X _ (by rw [len])
  have mm : gap (X++[L a]) (M a)=[] := by
    apply noGap
    change (line _ (a+2)).father≤a+1
    rw [l];exact le_rfl
  have ss : gap (X++[L a]++[M a]) (S a)=[] := by
    apply noGap
    change (line _ (a+2)).father≤a+1
    rw [lineInitial (List.prefix_append (X++[L a]) [M a])
      (by rw [List.length_append,List.length_singleton,len]) (by omega),l]
    exact le_rfl
  change scan (Y.length+1+1+1) X bk (L a::M a::S a::Y) = _
  rw [step_scan]
  change scan (Y.length+1+1) (X++[L a]) (bk++[[]]) (M a::S a::Y) = _
  rw [step_scan,show markCompletion (X++[L a]) (bk++[[]]) (M a)=M a by rfl,mm]
  change scan (Y.length+1) (X++[L a]++[M a]) (bk++[[]]++[[]]) (S a::Y) = _
  rw [step_scan,show markCompletion (X++[L a]++[M a]) (bk++[[]]++[[]]) (S a)=S a by rfl,ss]
  change scan Y.length (X++[L a]++[M a]++[S a]) (bk++[[]]++[[]]++[[]]) Y = _
  simp only [List.append_assoc];rfl

theorem add_one (j : ℕ) (Y : Diagram) (bk : Book) :
    scan ((strips (j+1)).drop 6 ++ Y).length (strips 1) bk ((strips (j+1)).drop 6 ++ Y) =
    scan Y.length (strips (j+1)) (bk++List.replicate (3*j) []) Y := by
  induction j generalizing Y with
  | zero => simp [show (strips 1).drop 6=[] by rfl]
  | succ j ih =>
    have a : 6≤(strips (j+1)).length := by rw [size,inc];unfold root;omega
    rw [strips.eq_2 (j+1),List.drop_append_of_le_length a,List.append_assoc,ih,no_addition _ _ _ _
      (size (j+1)),List.append_assoc,Nat.mul_succ,List.replicate_add]
    rfl

theorem formula (j : ℕ) : expand pivotD j=strips (j+1) := by
  have e : pivotD.dropLast=strips 1 := by rw [init,raw,List.dropLast_concat]
  have u := add_one j [] (List.replicate 6 [])
  rw [List.append_nil,List.length_nil,scan] at u
  rw [expand,all_copies,raw,List.dropLast_concat,e,show pivotD.length-1=6 by rw [init];rfl]
  exact u

theorem actual (m : ℕ) : op pivotD (m+2)=strips (m+2) := by
  have h : 0<(active pivotD).pivot := by rw [init,active_raw];exact Nat.zero_lt_succ _
  rw [expand_op h,formula]

#print axioms advance
#print axioms actual
end IBLP.Shift.Weak
