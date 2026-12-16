import IBLPShift.Standard

/-! Low controls with pivot 1. Once the input has been scanned, a
copy by either control undergoes no further completion. -/
namespace IBLP.Shift
open WF030
variable {X Y U : Diagram} {r : Line} {n x b i : Nat}

theorem blank_eq (h : Shape r n) (k : r.marks.Pairwise (·≤·)) (X : Diagram) (m : Nat) :
    markCompletion X (List.replicate m []) r = r := by
  have left : r.marks.flatMap (record X (List.replicate m []) r)=[] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => emptyRecords _ _ _ _)
  have right : r.marks.flatMap (fun b => List.range' (b+1)
      (record X (List.replicate m []) r b).length)=[] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => by rw [emptyRecords];rfl
  have same : ordered r.marks=r.marks :=
    List.mergeSort_of_pairwise (k.imp fun a => decide_eq_true a)
  unfold markCompletion
  split
  · rfl
  dsimp only
  rw [left,right]
  simp only [List.length_nil,Nat.add_zero,List.append_nil,sortedSelf h.inc,same]

theorem dry (h : Clean (X++Y)) (d : Rows (X++Y)) (n : Nat) :
    scan Y.length X (List.replicate n []) Y = X++Y := by
  induction Y generalizing X n with
  | nil => simp [scan]
  | cons r Y ih =>
    have a : Settled (X++r::Y) r ∧ Shape r (X.length+1) := by
      have hi : X.length+1≤(X++r::Y).length := by simp
      have e : line (X++r::Y) (X.length+1) = r := lineApp X _ rfl 0
      have v := (show Settled (X++r::Y) (line (X++r::Y) (X.length+1)) ∧
        Shape (line (X++r::Y) (X.length+1)) (X.length+1) from
        ⟨h _ (by omega) hi,d _ (by omega) hi⟩)
      rwa [e] at v
    obtain ⟨⟨_,sort,low⟩,sh⟩ := a
    have zero : gap X r=[] := by
      by_cases z : r.period=1
      · simp [gap,z]
      have large : 1<r.period := by have:=sh.pos;omega
      have l : r.center≤X.length := Nat.le_of_lt_succ (sh.beforeEnd (j:=r.count)
        (by have:=sh.sum;omega))
      have po := Nat.lt_of_le_of_lt (Nat.zero_le _) sh.pivotCenter
      exact noGap (by rw [← lineInitial (List.prefix_append X (r::Y)) l po]; exact low large)
    rw [List.length_cons,step_scan,blank_eq sh sort,zero]
    have book : List.replicate n ([]:List Nat)++[[]]=List.replicate (n+1) [] := by
      rw [reps];rfl
    change scan Y.length (X++[r]) (List.replicate n []++[[]]) Y = _
    rw [book,show X++r::Y=X++[r]++Y by simp]
    exact ih (by simpa) (by simpa) _

def extra (X : Diagram) (c : Nat) : Diagram :=
  X ++ [⟨1,if c=0 then [1,X.length+1] else [0,1,X.length+1],[]⟩]

@[simp] theorem extra_drop (X : Diagram) (c : Nat) : (extra X c).dropLast=X :=
  List.dropLast_concat
@[simp] theorem extra_pivot (X : Diagram) (c : Nat) : (active (extra X c)).pivot=1 := by
  by_cases z : c=0 <;> simp [extra,active,z,Line.pivot,Line.atN,Line.count]
@[simp] theorem extra_length (X : Diagram) (c : Nat) : (extra X c).length=X.length+1 := by
  simp [extra]

def repeatFrom (X : Diagram) (c : Nat) : Nat → Diagram
  | 0 => []
  | i+1 => X ++ (repeatFrom X c i).map
    (pushLine (fun v => if v=0 then c else X.length+v))

namespace Link
variable (s : Link)

theorem join_rows (h : Rows X) : Rows (s.join X) := by
  intro i p l
  by_cases a : i≤s.first.length
  · rw [lineInitial (X:=s.first) (Y:=s.join X) (List.prefix_append _ _) a p]
    exact s.rows _ p a
  let j := i-s.first.length
  have e : 0<j := by unfold j;omega
  have o : j≤X.length := by rw [s.size] at l;unfold j;omega
  rw [show i=s.addr j by rw [s.pos e];unfold j;omega,s.line_eq X e o,s.pos e]
  exact s.shape (h _ e o) e

theorem join_clean (a : Clean s.first) (b : Rows X) (c : Clean X) : Clean (s.join X) := by
  intro i p l
  by_cases w : i≤s.first.length
  · have sub : s.first <+: s.join X := List.prefix_append _ _
    rw [lineInitial sub w p]
    exact settled_move (s.rows i p w) (a i p w) (fun _ lo hi => lineInitial sub (by omega) lo)
  let j := i-s.first.length
  have e : 0<j := by unfold j;omega
  have o : j≤X.length := by rw [s.size] at l;unfold j;omega
  rw [show i=s.addr j by rw [s.pos e];unfold j;omega,s.line_eq X e o]
  have sh := b _ e o
  obtain ⟨d,m,v⟩ := c j e o
  refine ⟨by simpa [Kind],m.map s.addr (fun _ _ h => s.le.mpr h),?_⟩
  intro z
  have g := v z
  have cp := Nat.lt_of_le_of_lt (Nat.zero_le _) sh.pivotCenter
  have l : (line X j).center ≤ X.length :=
    Nat.le_trans (sh.bounded ((line X j).idxMem sh.within)) o
  rw [s.center_eq sh,s.pivot_eq sh,s.line_eq _ cp l,s.father_eq (b _ cp l)]
  exact s.le.mpr g

abbrev rep (i : Nat) := repeatFrom s.first s.base i

theorem rep_next (n : Nat) : s.rep (n+1) = s.join (s.rep n) := rfl
theorem rep_rows (h : Clean s.first) (n : Nat) : Rows (s.rep n) ∧ Clean (s.rep n) := by
  induction n with
  | zero => exact ⟨fun i l u => by change i≤0 at u;omega,fun i l u => by change i≤0 at u;omega⟩
  | succ n ih => exact ⟨s.join_rows ih.1,s.join_clean h ih.1 ih.2⟩

theorem control (u : s.base≤1) :
    (active (extra s.first s.base)).ap (extra s.first s.base).length=s.addr := by
  funext x
  have e : s.base=0 ∨ s.base=1 := by omega
  rcases e with e|e <;> cases x with
  | zero => simp [addr,e,Line.ap,extra,active,Line.minPt,Line.atN,Line.pivot,Line.count]
  | succ x =>
    simp [addr,e,Line.ap,extra,active,Line.minPt,Line.pivot,Line.atN,Line.count,Nat.add_comm,
      Nat.add_left_comm]

theorem first_copy (u : s.base≤1) :
    copy (extra s.first s.base) = s.join (extra s.first s.base) := by
  rw [copy,extra_drop,extra_pivot,Nat.sub_self,List.drop_zero,join]
  apply congrArg (s.first ++ ·)
  apply List.map_congr_left
  intro r _
  have ok (b : Nat) : survives (extra s.first s.base) (active (extra s.first s.base)) r b = true := by
    rw [survives,extra_pivot,List.find?_eq_none.mpr (by
      intro x m
      have : 0<x := Nat.lt_of_le_of_lt (Nat.zero_le _) (chase_pos m)
      simp;omega)]
  rw [transfer,List.filter_eq_self.mpr (fun _ _ => ok _),s.control u]
  rfl

theorem copies_tail (X : Diagram) (i : Nat) : copies X (i+1)=copies (copy X) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg copy ih

theorem copies_extra (u : s.base≤1) (g : Sound (extra s.first s.base)) (n : Nat) :
    (copies (extra s.first s.base) n).dropLast=s.rep (n+1) := by
  have b := bare_of g (by rw [extra_pivot];decide)
  induction n with
  | zero => simp [copies,rep,repeatFrom]
  | succ n ih =>
    have hn := (b.all n).room
    have ne := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hn)
    rw [copies_tail,s.first_copy u,s.copies_eq b,s.drop ne,ih,s.rep_next (n+1)]

theorem expand_extra (u : s.base≤1) (g : Sound (extra s.first s.base))
    (h : Clean s.first) (n : Nat) :
    expand (extra s.first s.base) n = s.rep (n+1) := by
  rw [expand,s.copies_extra u g,extra_length,Nat.add_sub_cancel,extra_drop]
  have d : s.first ++ (s.rep (n+1)).drop s.first.length = s.rep (n+1) :=
    List.prefix_iff_eq_append.mp (List.prefix_append _ _)
  have a := s.rep_rows h (n+1)
  rw [dry (by rw [d];exact a.2) (by rw [d];exact a.1),d]

theorem full_extra (u : s.base≤1) (g : Sound (extra s.first s.base))
    (h : Clean s.first) (n : Nat) :
    op (extra s.first s.base) (n+2) = s.rep (n+2) := by
  rw [expand_op (by simp),s.expand_extra u g h]

end Link
#print axioms Link.full_extra
end IBLP.Shift
