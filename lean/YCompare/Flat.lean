import IBLPShift.At02
import OneYTruth.PairPTO.Exact

/-! The low 1-Y fragment: a zero-based array of optional parents is
converted into genuine unmarked two-point iBLP rows. The terminal
level-zero copy equation is verified for every number of blocks. -/
namespace YCompare.Flat
open IBLP IBLP.WF030 OneY
variable {n x y b : ℕ} {f g : ℕ → ℕ}

def point (p i : ℕ) : Line := ⟨1,[p,i+1],[]⟩
def rows (f : ℕ → ℕ) (n : ℕ) := (List.range n).map (fun i => point (f i) i)
def idx (p : Option ℕ) := (p.map Nat.succ).getD 0

@[simp] theorem len (f : ℕ → ℕ) (n : ℕ) : (rows f n).length=n := by simp [rows]
theorem append (f : ℕ → ℕ) (n : ℕ) : rows f (n+1)=rows f n++[point (f n) n] := by
  simp [rows,List.range_succ]
theorem ext (h : ∀ i, i < n → f i = g i) : rows f n=rows g n := by
  unfold rows
  apply List.map_congr_left
  intro i e
  rw [h i (List.mem_range.mp e)]

theorem sliced {n m : ℕ} (h : m ≤ n) :
    rows f n=rows f m++(List.range (n-m)).map (fun i => point (f (m+i)) (m+i)) := by
  unfold rows
  conv => lhs;rw [←Nat.add_sub_of_le h,List.range_add]
  simp only [List.map_append,List.map_map,Function.comp_def]

theorem scan_plain (X : Diagram) (B : Book) {L : Diagram}
    (h : ∀ u ∈ L, u.period=1 ∧ u.marks=[]) : scan L.length X B L=X++L := by
  induction L generalizing X B with
  | nil => simp [scan]
  | cons r tail ih =>
    obtain ⟨k,t⟩ := h r (by simp)
    have a : markCompletion X B r=r := by simp [markCompletion,t]
    have f : IBLP.gap X r=[] := by simp [IBLP.gap,k]
    rw [List.length_cons,scan,a,f]
    change scan tail.length (X++[r]) _ tail = _
    rw [ih _ _ (fun _ b => h _ (List.mem_cons_of_mem _ b))]
    simp

/-- At each copy step, only a suffix of the current prefix is read.
Every edge into the old part stays fixed and all others move by n-m. -/
theorem copy_one (h : y<x) (move : ∀ i, i < x-y →
    f (x+i) = if f (y+i) ≤ y then f (y+i) else f (y+i)+(x-y)) :
    copy (rows f x ++ [point (y+1) x]) =
      rows f (x+(x-y)) ++ [point (x+1) (x+(x-y))] := by
  let A := rows f x ++ [point (y+1) x]
  have act : active A = point (y+1) x := by simp [A,active]
  have al : A.length=x+1 := by simp [A]
  have map (v : ℕ) : (point (y+1) x).ap A.length v =
      if v ≤ y then v else v+(x-y) := by
    change (if v < y+1 then v else if y+1 ≤ v then v+(A.length-(y+1)) else _) = _
    rw [al,Nat.add_sub_add_right]
    split_ifs <;> omega
  have a1 : (point (y+1) x).ap A.length (y+1)=x+1 := by rw [map];split <;> omega
  have a2 : (point (y+1) x).ap A.length (x+1)=x+(x-y)+1 := by rw [map];split <;> omega
  have byrow (i) (l : i<x-y) :
      transfer A (point (y+1) x) (point (f (y+i)) (y+i)) = point (f (x+i)) (x+i) := by
    have a3 : (point (y+1) x).ap A.length (y+i+1)=x+i+1 := by rw [map];split <;> omega
    simp only [transfer,point,List.map_cons,List.filter_nil,List.map_nil]
    exact congrArg (fun v => Line.mk 1 v [])
      (congrArg₂ List.cons ((map _).trans (move _ l).symm) (congrArg (fun v => [v]) a3))
  have last : transfer A (point (y+1) x) (point (y+1) x) = point (x+1) (x+(x-y)) := by
    change Line.mk 1 [_,_] [] = _
    exact congrArg (fun v => Line.mk 1 v [])
      (congrArg₂ List.cons a1 (congrArg (fun v => [v]) a2))
  have mid : A.drop y=(List.range (x-y)).map (fun i => point (f (y+i)) (y+i)) ++ [point (y+1) x] := by
    unfold A
    rw [sliced (f:=f) h.le, List.append_assoc,List.drop_left' (len f y)]
  have front : A.dropLast=rows f x := List.dropLast_concat
  change copy A=_
  rw [copy,front,act,show (point (y+1) x).pivot-1=y from rfl,mid,List.map_append,List.map_map,
    List.map_singleton,last,←List.append_assoc,sliced (f:=f) (Nat.le_add_right x (x-y)),Nat.add_sub_cancel_left]
  congr 2
  apply List.map_congr_left
  exact fun i l => byrow _ (List.mem_range.mp l)

theorem expand_many (h : y<x) (ctrl : f x=y+1)
    (agree : ∀ i, i<x → f i=g i)
    (step : ∀ k i, i<x-y → g (x+k*(x-y)+i) =
      if g (y+k*(x-y)+i) ≤ y+k*(x-y) then g (y+k*(x-y)+i)
      else g (y+k*(x-y)+i)+(x-y))
    (N : ℕ) : fs (rows f (x+1)) N = rows g (x+N*(x-y)) := by
  have init : rows f (x+1)=rows g x++[point (y+1) x] := by
    rw [append,ctrl,ext agree]
  have go (k : ℕ) : copies (rows f (x+1)) k =
      rows g (x+k*(x-y)) ++ [point (y+k*(x-y)+1) (x+k*(x-y))] := by
    induction k with
    | zero => simpa [copies] using init
    | succ k ih =>
      have h' : y+k*(x-y)<x+k*(x-y) := Nat.add_lt_add_right h _
      have d : (x+k*(x-y))-(y+k*(x-y))=x-y := Nat.add_sub_add_right _ _ _
      rw [copies,ih,copy_one h' (by rw [d]; exact step k),d,Nat.succ_mul]
      rw [←Nat.add_assoc,show y+(k*(x-y)+(x-y))=x+k*(x-y) by omega]
  have act : (active (rows f (x+1))).pivot = y+1 := by
    rw [init];simp [active];rfl
  rw [fs,act,if_neg (by omega),expand,go,List.dropLast_concat,len,Nat.add_sub_cancel,init,
    List.dropLast_concat,sliced (f:=g) (Nat.le_add_right x (N*(x-y)))]
  rw [List.drop_left' (len g x)]
  apply scan_plain
  intro u m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,rfl⟩

#print axioms expand_many
end YCompare.Flat
