import IBLPShift.Next

/-! Descend to the first epsilon extension without fixing the number of
same-height steps. For a two-point replacement we must rule out the two
low roots. The key determines both the count and the minimum point. -/
namespace IBLP.Shift
open WF030
variable {X Y U : Diagram} {r t : Line} {m n i : Nat}

def Many (X : Diagram) := ∀ j, 1<j → j≤X.length → 2≤(line X j).count
def HighRow (r : Line) := 2≤r.count ∨ 1<r.minPt

theorem key_data (sh : Shape r n) :
    r.key.length=r.count+1 ∧ r.key.getLast?=some r.minPt := by
  have a : r.pts.take 1=[r.minPt] := by
    have l := sh.longer
    unfold Line.minPt Line.atN
    cases e : r.pts with
    | nil => rw [e] at l; contradiction
    | cons => rfl
  simp [Line.key,a,Line.count,List.getLast?_append]

theorem high_move (a : Shape r n) (b : Shape t m) (e : r.key=t.key)
    (h : HighRow t) : HighRow r := by
  obtain ⟨u,w⟩ := key_data a
  obtain ⟨d,j⟩ := key_data b
  rw [e,d] at u
  rw [e,j] at w
  unfold HighRow at *
  rw [← Option.some.inj w,←Nat.succ.inj u]
  exact h

theorem first_one (s : Sound (X++[r])) (p : 0<r.pivot) :
    ∃ y, op (X++[r]) 1 = X++[y] ∧ y.key=(replacement (X++[r])).key := by
  let Z := X++[r]
  have l : Z.length=X.length+1 := List.length_append
  have d : Z.dropLast=X := List.dropLast_concat
  have a : active Z=r := by simp [Z,active]
  have pp : 0<(active Z).pivot := by rw [a];exact p
  obtain ⟨_,y,t,e,k⟩ := opFront (X:=Z) s.rows 1 (s.always _) (by decide) pp
  rw [d] at e
  have le := congrArg List.length e
  rw [op,if_neg (by omega),if_pos rfl,List.length_take,l,List.length_append,List.length_cons] at le
  have f : t=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst t
  exact ⟨_,e,k⟩

theorem min_zero (a : Shape r n) (p : r.pivot=1) (k : 2≤r.count) :
    r.count=2 ∧ r.minPt=0 := by
  have w := a.within
  have t := a.strictly (j:=0) (k:=r.count-1) (by omega) (by omega)
  change r.minPt < r.pivot at t
  by_cases l : r.count=2
  · omega
  have u := a.strictly (j:=1) (k:=r.count-1) (by omega) (by omega)
  have d := a.strictly (j:=0) (k:=1) (by omega) (by omega)
  unfold Line.pivot at p
  omega

theorem high_replacement (s : Sound (X++[r])) (k : Clean (X++[r])) (w : Many X)
    (u : HighRow r) : X++[r]=after X ∨ 0<r.pivot ∧ HighRow (replacement (X++[r])) := by
  let Z := X++[r]
  have l : Z.length=X.length+1 := List.length_append
  have a : active Z=r := by simp [Z,active]
  have n : 0<Z.length := by omega
  have h := s.rows.top n
  have j := k _ n (Nat.le_refl _)
  have g := s.indexed _ n (Nat.le_refl _)
  rw [← show X++[r]=Z from rfl] at a
  rw [a] at h
  rw [activeLine,a] at j g
  have src : Source r Z.length := ⟨h,g.window,j.1⟩
  have pos : 0<r.pivot := by
    rcases u with h2|l
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _)
        (h.strictly (j:=0) (k:=r.count-1) (by omega) (by have := h.within;omega))
    exact Nat.lt_of_lt_of_le (by omega) h.minimum
  by_cases v : r.pivot=1
  · have v2 : 2≤r.count := u.resolve_right (by have := h.minimum;omega)
    obtain ⟨c,t⟩ := min_zero h v v2
    by_cases y : r.period=1
    · have len : r.pts.length=3 := by have:=h.sum;omega
      have eq : r.pts=[0,1,X.length+1] := by
        apply List.ext_getElem?
        intro i
        match i with
        | 0 =>
          rw [Line.minPt,r.idx (by omega)] at t
          rw [List.getElem?_eq_getElem (by omega),t];rfl
        | 1 =>
          rw [Line.pivot,c,r.idx (by omega)] at v
          rw [List.getElem?_eq_getElem (by omega),v];rfl
        | 2 =>
          have q := h.last
          rw [List.getLast?_eq_getElem?,len,l] at q
          exact q
        | i+3 => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp)]
      have e := src.nostar (by omega)
      left
      apply congrArg (fun u => X++[u])
      cases r
      simp_all
    right
    refine ⟨pos,.inr ?_⟩
    change 1<(replacement Z).minPt
    have e : rootLine Z=⟨1,[0,1],[]⟩ := by
      rw [rootLine,a,v];exact first_line s k n
    rw [replacement,e,a]
    change 1<r.ap Z.length 0
    have d := Layout.applyIndex h (i:=0) h.posCount
    change r.ap Z.length r.minPt=_ at d
    rw [t,Nat.add_zero] at d
    rw [d]
    have m := h.strictly (j:=r.count-1) (k:=r.period)
      (by have:=h.pos;omega) h.len
    exact v ▸ m
  refine .inr ⟨pos,.inl ?_⟩
  have bound : r.pivot ≤ X.length := by have e : r.pivot<Z.length := h.pivotLt;omega
  change 2≤(replacement Z).count
  rw [replacement,transferCount,rootLine,a,lineInitial (X:=X) (Y:=Z)
    (List.prefix_append _ _) bound pos]
  exact w _ (by omega) bound

theorem to_after (s : Sound (X++[r])) (k : Clean (X++[r])) (w : Many X)
    (u : HighRow r) : Path (X++[r]) (after X) := by
  suffices ∀ T, Sound T → Clean T → (∃ a, T=X++[a] ∧ HighRow a) → Path T (after X) from
    this _ s k ⟨r,rfl,u⟩
  intro T sound
  induction sound with
  | @check Z rows idx ok next ih =>
    intro clean z
    obtain ⟨a,rfl,h⟩ := z
    have t := Sound.check rows idx ok next
    rcases high_replacement t clean w h with eq|⟨pos,v⟩
    · rw [eq];exact .here _
    obtain ⟨b,q,e⟩ := first_one t pos
    have sh : Shape b (op (X++[a]) 1).length := by
      have l : 0<(op (X++[a]) 1).length := by rw [q];simp
      have f := (t.next 1).rows.top l
      rw [show active (op (X++[a]) 1)=b by rw [q];simp [active]] at f
      exact f
    have ready := t.ready (by simpa [active] using pos)
    exact (Path.single _ 1 (ok 1)).trans (ih (by simp) 1 (clean.next t 1)
      ⟨b,q,high_move sh (ready.shaped rows) e v⟩)

#print axioms to_after
end IBLP.Shift
