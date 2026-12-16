import IBLP030

/-!
# Two attachments to a prefix in the actual DEN2 rules
Only the image of 0 is special. All positive addresses increase by
the length of the prefix, including row numbers and star positions.
-/
namespace IBLP.Shift
open WF030
structure Link where
  first : Diagram
  base : Nat
  bound : base ≤ first.length
  rows : Rows first

namespace Link
variable (s : Link) {r : Line} {x y n i : Nat} {X Y : Diagram}

def addr (x : Nat) := if x=0 then s.base else s.first.length+x
def ren := pushLine s.addr
def join (X : Diagram) := s.first ++ X.map s.ren

@[simp] theorem zero : s.addr 0 = s.base := rfl
theorem pos (h : 0<x) : s.addr x = s.first.length+x :=
  if_neg (Nat.ne_of_gt h)
@[simp] theorem succ (x : Nat) : s.addr (x+1)=s.first.length+(x+1) := s.pos (by omega)
theorem up (x : Nat) : x ≤ s.addr x := by unfold addr; split <;> omega
@[simp] theorem lt : s.addr x < s.addr y ↔ x < y := by
  have := s.bound; unfold addr; split <;> split <;> omega
@[simp] theorem le : s.addr x ≤ s.addr y ↔ x ≤ y := by
  have := s.bound; unfold addr; split <;> split <;> omega
@[simp] theorem inj : s.addr x = s.addr y ↔ x = y := by
  have := s.bound; unfold addr; split <;> split <;> omega

@[simp] theorem mem {l : List Nat} : s.addr x ∈ l.map s.addr ↔ x∈l := by
  simp
theorem many (h : 0<x) (n : Nat) :
    (List.range' x n).map s.addr = List.range' (s.first.length+x) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,s.pos h,ih (by omega),Nat.add_assoc]

theorem sort (l : List Nat) : (ordered l).map s.addr = ordered (l.map s.addr) := by
  apply List.map_mergeSort
  intro a _ b _
  simp

@[simp] theorem idx (l : List Nat) (x : Nat) : (l.map s.addr).idxOf (s.addr x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a=x
    · subst a; simp
    have d : (a == x) = false := by simp [h]
    have e : (s.addr a == s.addr x) = false := by simp [h]
    simp only [List.map_cons,List.idxOf_cons,e,d,ih]

@[simp] theorem count (r : Line) : (s.ren r).count=r.count := by
  simp [Line.count,ren,pushLine]
@[simp] theorem per (r : Line) : (s.ren r).period=r.period := rfl
@[simp] theorem pts (r : Line) : (s.ren r).pts=r.pts.map s.addr := rfl
@[simp] theorem marks (r : Line) : (s.ren r).marks=r.marks.map s.addr := rfl
@[simp] theorem size (X : Diagram) : (s.join X).length=s.first.length+X.length := by
  simp [join]
@[simp] theorem join_empty : s.join [] = s.first := by simp [join]
theorem join_app (X Y : Diagram) : s.join (X++Y) = s.join X ++ Y.map s.ren := by
  simp [join]
theorem drop (ne : X≠[]) : (s.join X).dropLast=s.join X.dropLast := by
  rw [join,join,List.dropLast_append_of_ne_nil (by simpa),← List.map_dropLast]
theorem active_eq (ne : X≠[]) : active (s.join X) = s.ren (active X) := by
  cases e : X.getLast? with
  | none => simp [ne] at e
  | some r => obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp e; simp [active,join]
theorem line_eq (X : Diagram) (p : 0<x) (h : x≤X.length) :
    line (s.join X) (s.addr x) = s.ren (line X x) := by
  rw [s.pos p,join,line,line,List.getElem?_append_right (by omega),
    show s.first.length+x-1-s.first.length=x-1 by omega,List.getElem?_map,
    List.getElem?_eq_getElem (show x-1 < X.length by omega)]
  rfl

theorem lookup (r : Line) (e : i < r.pts.length) :
    (s.ren r).atN i = s.addr (r.atN i) :=
  (show Mapped s.addr r (s.ren r) from ⟨rfl,rfl⟩).val e

theorem min_eq (a : Shape r n) : (s.ren r).minPt = s.addr r.minPt :=
  s.lookup _ (by have := a.longer;omega)
theorem pivot_eq (a : Shape r n) : (s.ren r).pivot = s.addr r.pivot := by
  rw [Line.pivot,s.count,s.lookup _ (by have := a.within;omega)];rfl
theorem father_eq (a : Shape r n) : (s.ren r).father = s.addr r.father := by
  rw [Line.father,s.pts,List.length_map,s.lookup _ (by have := a.longer;omega)];rfl
theorem center_eq (a : Shape r n) : (s.ren r).center = s.addr r.center := by
  rw [Line.center,s.count,s.lookup _ a.within];rfl

theorem paired_eq (m : x∈r.pts) :
    (s.ren r).paired (s.addr x) = s.addr (r.paired x) := by
  rw [Line.paired,s.pts,s.idx,s.per,s.lookup _ (by have:=List.idxOf_lt_length_of_mem m;omega)]
  rfl
theorem after_eq (m : x∈r.pts) (a : Shape r n) :
    (s.ren r).afterPaired (s.addr x) = s.addr (r.afterPaired x) := by
  rw [Line.afterPaired,s.pts,s.idx,s.per,
    s.lookup _ (by have:=List.idxOf_lt_length_of_mem m;have:=a.pos;have:=a.longer;omega)]
  rfl

theorem shape (a : Shape r n) (hn : 0<n) : Shape (s.ren r) (s.first.length+n) := by
  refine ⟨?_,?_,a.pos,?_,?_⟩
  · rw [s.pts]
    exact a.inc.map _ (fun _ _ h => s.lt.mpr h)
  · rw [s.pts,List.getLast?_map,a.last,Option.map_some,s.pos hn]
  · simpa using a.len
  · simpa using a.kind

theorem over : ∀ {X : Diagram} {x : Nat}, X.length < x → line X x = default := by
  intro X x e
  simp [line,List.getElem?_eq_none (show X.length ≤ x-1 by omega)]

theorem chase_eq (h : Rows X) (t : Nat) {m l : Nat} (e : x≤m) (f : x≤l) :
    chase (s.join X) (s.addr t) l (s.addr x) = (chase X t m x).map s.addr := by
  induction x using Nat.strongRecOn generalizing m l with
  | ind x ih =>
    by_cases b : x≤t
    · have d := s.le.mpr b
      cases l <;> cases m <;> simp [chase,b,d]
    have pos : 0<x := by omega
    cases m with
    | zero => omega
    | succ m =>
      cases l with
      | zero => omega
      | succ l =>
        rw [chase,chase,if_neg (mt s.le.mp b),if_neg b,List.map_cons]
        by_cases a : x≤X.length
        · have sh := h x pos a
          rw [s.line_eq X pos a,s.pivot_eq sh,ih _ sh.pivotLt (show _ ≤ m by have:=sh.pivotLt;omega)
            (show _ ≤ l by have:=sh.pivotLt;omega)]
        rw [over (show X.length<x by omega),over (show (s.join X).length<s.addr x by
          rw [s.size,s.pos pos];omega)]
        change s.addr x :: chase _ _ l 0 = s.addr x :: (chase _ _ m 0).map _
        cases l <;> cases m <;> simp [chase]

theorem trace_eq (h : Rows X) (m : x∈r.pts) :
    trace (s.join X) (s.ren r) (s.addr x) = (trace X r x).map s.addr := by
  rw [trace,trace,s.paired_eq m,s.chase_eq h _ (Nat.le_refl _) (s.up x)]

theorem inside_eq (h : Rows X) (t : Nat) {m l : Nat} (e : x≤m) (f : x≤l) :
    inside (s.join X) (s.addr t) l (s.addr x) = (inside X t m x).map s.addr := by
  induction x using Nat.strongRecOn generalizing m l with
  | ind x ih =>
    by_cases z : x=0
    · subst x
      have g : (line (s.join X) (s.addr 0)).father ≤ s.addr t := by
        rw [s.zero]
        by_cases b : s.base=0
        · rw [b]
          by_cases a : (s.join X).length=0
          · rw [List.eq_nil_of_length_eq_zero a];exact Nat.zero_le _
          have st : Rows (s.join X) := by
            intro j p l
            by_cases i : j≤s.first.length
            · rw [lineInitial (X:=s.first) (Y:=s.join X) (List.prefix_append _ _) i p]; exact s.rows _ p i
            let k := j-s.first.length
            have e : 0<k := by unfold k;omega
            have o : k≤X.length := by rw [s.size] at l;unfold k;omega
            rw [show j=s.addr k by rw [s.pos e];unfold k;omega,
              s.line_eq X e o,s.pos e]
            exact s.shape (h _ e o) e
          have u := (st 1 (by decide) (by omega)).left
          change (line (s.join X) 0).father<1 at u
          omega
        have l := s.rows s.base (by omega) s.bound
        rw [lineInitial (X:=s.first) (Y:=s.join X) (List.prefix_append _ _) s.bound (by omega)]
        have := l.left
        have := s.le (x:=0) (y:=t)
        rw [s.zero] at this
        omega
      have a : (line X 0).father≤t := by
        by_cases b : X.length=0
        · rw [List.eq_nil_of_length_eq_zero b];exact Nat.zero_le _
        have u := (h 1 (by decide) (by omega)).left
        change (line X 0).father<1 at u
        omega
      cases m <;> cases l <;> simp only [inside,if_pos a,if_pos g,List.map_nil]
    have po : 0<x := by omega
    cases m with
    | zero => omega
    | succ m =>
      cases l with
      | zero => omega
      | succ l =>
        by_cases a : x≤X.length
        · have sh := h x po a
          rw [inside,inside,s.line_eq X po a,s.father_eq sh]
          simp only [le]
          split
          · rfl
          rw [List.map_cons,ih _ sh.left (show _ ≤ m by have:=sh.left;omega) (show _ ≤ l by have:=sh.left;omega)]
        rw [inside,inside,over (show X.length<x by omega),
            over (show (s.join X).length<s.addr x by rw [s.size,s.pos po];omega)]
        rw [if_pos (show (default:Line).father≤s.addr t from Nat.zero_le _),if_pos (show (default:Line).father≤t from Nat.zero_le _)];rfl

end Link
end IBLP.Shift
