import IBLPShift.Normalize

/-! All standard diagrams at or below 030 are settled in the precise
sense needed to repeat a translated copy without a second insertion. -/
namespace IBLP.Shift
open WF030
variable {X Y U : Diagram} {r : Line} {n t x y m i : Nat} {b : Book} {T : List Nat}

theorem packet_line (X : Diagram) (a : Line) (T : List Nat) (i : Nat) :
    line (X++family (X.length+1) a T) (X.length+1+i) =
      native (X.length+1) a T i :=
  lineApp _ _ rfl _

theorem push_clean (h : Clean X) (a : Source r (X.length+1))
    (s : Sound (X++family (X.length+1) (markCompletion X b r)
       (gap X (markCompletion X b r)))) :
    Clean (X++family (X.length+1) (markCompletion X b r) (gap X (markCompletion X b r))) := by
  let v := markCompletion X b r
  let t := gap X v
  let P := family (X.length+1) v t
  have sub : X <+: X++P := List.prefix_append _ _
  have size : (X++P).length=X.length+(t.length+1) := by
    unfold P
    rw [List.length_append,family_length]
  have sh := (s.prefix sub).rows
  have top : Shape (native (X.length+1) v t t.length) (X.length+1+t.length) := by
    rw [←packet_line];apply s.rows;omega
    change _ ≤ (X++P).length;omega
  obtain ⟨ss,k⟩ := a.prepared top
  have small : ∀ x∈v.marks, x<X.length+1 := by
    have l : X.length+1≤(X++P).length := by omega
    have d := s.indexed (X.length+1+0) (by omega) l
    have g := s.rows (X.length+1+0) (by omega) l
    rw [packet_line] at d g
    intro x mx
    have inM : x∈(native (X.length+1) v t 0).marks := by
      rw [nativeMarks _ _ (Nat.zero_le _),List.range'_zero,List.append_nil];exact mx
    exact ((d.window _ inM).data g).2.1
  intro i p l
  change i≤(X++P).length at l
  by_cases f : i≤X.length
  · rw [lineInitial sub f p]
    exact settled_move (sh _ p f) (h i p f) (fun _ w d => lineInitial sub (Nat.le_trans d f) w)
  let j := i-(X.length+1)
  have jl : j≤t.length := by unfold j;omega
  rw [show i=X.length+1+j by unfold j;omega,packet_line]
  exact native_settled sh ss k (markSort _ _ _) jl small sub

theorem scan_clean (h : Clean X) (u : Suffix X.length U) (s : Sound (scan n X b U)) :
    Clean (scan n X b U) := by
  induction n generalizing X b U with
  | zero => exact h
  | succ n ih =>
    cases U with
    | nil => exact h
    | cons r t =>
      rw [step_scan] at s ⊢
      exact ih (push_clean h u.hd (s.prefix (scanPrior ..))) u.step s

theorem Clean.expand (h : Clean X) (s : Sound X) (p : 0<(active X).pivot) (n : Nat) :
    Clean (IBLP.expand X (n+1)) :=
  scan_clean (h.initial s.rows (List.dropLast_prefix X)) (originals s h.kinds p _)
    (expand_sound s p n)

theorem Clean.next (h : Clean X) (s : Sound X) (n : Nat) : Clean (op X n) := by
  by_cases q : n=0 ∨ (active X).pivot=0
  · rw [op,if_pos q]
    exact h.initial s.rows (List.dropLast_prefix X)
  have p : 0<(active X).pivot := by omega
  match n with
  | 0 => omega
  | 1 =>
    rw [op,if_neg q,if_pos rfl]
    exact (h.expand s p 0).initial (expand_sound s p 0).rows (List.take_prefix _ _)
  | t+2 => rw [expand_op p t];exact h.expand s p t

theorem cleanD : Clean IBLP.D := by
  intro i p l
  change i≤6 at l
  have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Settled,Kind,IBLP.D,IBLP.B,four,IBLP.base,line,Line.center,Line.pivot,
      Line.atN,Line.father,Line.count]

theorem clean (h : Path IBLP.D X) : Clean X := by
  have t {Y Z : Diagram} (p : Path Y Z) : Sound Y → Clean Y → Clean Z := by
    induction p with
    | here => exact fun _ h => h
    | next p n _ ih => exact fun s h => (ih s h).next (s.ofPath p) n
  exact t h sound030 cleanD

theorem flatRow (h : Source r n) (p : r.pivot=0) : r=⟨1,[0,n],[]⟩ := by
  have c : r.count=1 := by
    have a := h.sh.posCount
    have b := h.sh.within
    by_cases e : r.count=1
    · exact e
    have g := h.sh.strictly (j:=0) (k:=r.count-1) (by omega) (by omega)
    unfold Line.pivot at p;omega
  have l := h.kind.2 c
  have len : r.pts.length=2 := by have:=h.sh.sum;omega
  have e : r.pts=[0,n] := by
    have z : r.pts[0]?=some 0 := by
      rw [List.getElem?_eq_getElem (by omega)]
      rw [Line.pivot,c,r.idx (by omega)] at p
      exact congrArg some p
    have b := h.sh.last
    rw [List.getLast?_eq_getElem?,len] at b
    apply List.ext_getElem?;intro i
    match i with
    | 0 => exact z
    | 1 => exact b
    | i+2 => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp)]
  have m := h.nostar (by omega)
  cases r
  simp_all

theorem first_line (s : Sound X) (h : Clean X) (a : 0<X.length) :
    line X 1=⟨1,[0,1],[]⟩ := by
  have sh := s.rows 1 (by decide) a
  exact flatRow ⟨sh,(s.indexed _ (by decide) a).window,(h _ (by decide) a).1⟩
    (by have := sh.pivotLt;omega)

theorem last_line (s : Sound X) (h : Clean X) (a : 0<X.length) (q : (active X).pivot=0) :
    active X=⟨1,[0,X.length],[]⟩ := by
  rw [←activeLine] at q ⊢
  exact flatRow ⟨s.rows _ a (Nat.le_refl _),(s.indexed _ a (Nat.le_refl _)).window,
    (h _ a (Nat.le_refl _)).1⟩ q

#print axioms clean
#print axioms last_line
end IBLP.Shift
