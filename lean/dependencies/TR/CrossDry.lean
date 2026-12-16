import TR.CrossRaw

/-! No star in the translated B tail can see the nonempty journal
record on the A-stair at b. Its central pivots are adjacent. -/
namespace IBLP.Shift.TR.Cross
open WF030
variable {V T X Y P : Diagram} {r : Line} {a b d i j n : ℕ} {bk : Book}

theorem port_source (l : 1<a) (h : a<b) (s : Source r i) (d : ℕ) :
    Source (pushLine (port a b d) r) (port a b d i) := by
  have w := s.sh.sum
  refine ⟨port_shape l h s.sh d,?_,?_⟩
  · intro x e
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp e
    obtain ⟨j,z,q,rfl⟩ := s.window _ m
    exact ⟨j,z,by simpa only [pushLine,Line.count,List.length_map] using q,
      port_point (by change r.period+j < _;omega)⟩
  simpa only [Kind,pushLine,Line.count,List.length_map] using s.kind

def Blank (b : ℕ) (bk : Book) := ∀ i, b≤ i → bk[i]?.getD []=[]

theorem blank_add (ok : Blank b bk) : Blank b (bk++[[]]) := by
  intro i p
  by_cases w : i<bk.length
  · rw [List.getElem?_append_left w];exact ok _ p
  rw [List.getElem?_append_right (by omega)];cases i-bk.length <;> rfl

theorem fresh (bk : Book) (u : bk.length+1=b) (g : List ℕ) :
    Blank b (bk++g::List.replicate g.length []) := by
  intro i h
  rw [List.getElem?_append_right (by omega)]
  obtain ⟨k,w⟩ : ∃ k, i-bk.length=k+1 := ⟨i-bk.length-1,by omega⟩
  rw [w,List.getElem?_cons_succ,List.getElem?_replicate]
  split <;> rfl

theorem quiet_row (ok : Blank b bk) (s : Source r n)
    (u : r.marks.Pairwise (·≤·)) (v : ∀ x∈r.marks, b ≤ r.paired x) (X : Diagram) :
    markCompletion X bk r=r := by
  have empty (x : ℕ) (w : x∈r.marks) : record X bk r x=[] := by
    obtain ⟨z,_,p⟩ := last_pos (X:=X) s w
    have h : r.paired x < z := chase_pos (List.mem_of_getLast? p)
    rw [record,p,Option.getD_some]
    exact ok _ (by have := v x w;omega)
  have left : r.marks.flatMap (record X bk r)=[] :=
    List.flatMap_eq_nil_iff.mpr empty
  have right : r.marks.flatMap (fun z => List.range' (z+1) (record X bk r z).length)=[] :=
    List.flatMap_eq_nil_iff.mpr fun z h => by rw [empty z h];rfl
  have same : ordered r.marks=r.marks :=
    List.mergeSort_of_pairwise (u.imp fun a => decide_eq_true a)
  unfold markCompletion
  split
  · rfl
  dsimp only
  rw [left,right]
  simp only [List.length_nil,Nat.add_zero,List.append_nil,sortedSelf s.sh.inc,same]

theorem view_tail (V P : Diagram) (a b d : ℕ) (i : ℕ) (p : 0< i)
    (le : i≤P.length) (u : V.length=b+d) :
    line (V++band P a b d) (port a b d (3+i)) =
       pushLine (port a b d) (line P i) := by
  have f : port a b d (3+i) = V.length+1+(i-1) := by unfold port;split_ifs <;> omega
  rw [f,lineApp V _ rfl]
  exact (read_band P p).resolve_right (by omega)

theorem dry_gap (s : Skeleton (P++r::Y)) (l : 1<a) (h : a<b) (u : V.length=b+d) :
    gap (V++band P a b d) (pushLine (port a b d) r)=[] := by
  have w : P.length+1 ≤ (P++r::Y).length := by simp
  have f : line (P++r::Y) (P.length+1)=r := lineApp _ _ rfl 0
  have v := s.row _ (Nat.zero_lt_succ _) w
  have g := s.fit _ (Nat.zero_lt_succ _) w
  rw [f] at v g
  by_cases e : r.period=1
  · simp [gap,pushLine,e]
  have lg : 1<r.period := by have:=v.sh.pos;omega
  have lim := v.sh.beforeEnd (j:=r.count) (by have:=v.sh.sum;omega)
  have ch : 4≤r.center := (bounds v.sh (s.start r (by simp))).2
  have le : r.center-3 ≤ P.length := by change r.center < _ at lim;omega
  specialize g lg
  rw [lineInitial (List.prefix_append P (r::Y)) le (by omega)] at g
  have row := s.row _ (by omega : 0<r.center-3) (le.trans (List.prefix_append P (r::Y)).length_le)
  rw [lineInitial (List.prefix_append P (r::Y)) le (by omega)] at row
  apply noGap
  rw [(pushed _ r).pivot v.sh,(pushed _ r).center v.sh,
     show port a b d r.center=port a b d (3+(r.center-3)) from
       congrArg (port a b d) (Nat.add_sub_of_le (by omega)).symm,
     view_tail _ _ _ _ _ _ (by omega) le u,(pushed ..).father row.sh]
  exact (port_mono l h d).monotone g

theorem scan_part (l : 1<a) (h : a<b) (u : V.length=b+d)
    (P T : Diagram) (s : Skeleton (P++T)) (ok : Blank b bk) (Y : Diagram) :
    ∃ bz : Book, bz.length=bk.length+T.length ∧ scan (T.length+Y.length) (V++band P a b d) bk (band T a b d++Y) =
       scan Y.length (V++band (P++T) a b d) bz Y := by
  induction T generalizing P bk with
  | nil => exact ⟨bk,by simp [band]⟩
  | cons r T ih =>
    have v := s.row (P.length+1) (by omega) (by simp)
    rw [show line (P++r::T) (P.length+1)=r from lineApp _ _ rfl 0] at v
    have inc := (s.inc r (by simp)).map (port a b d)
      (fun _ _ step => (port_mono l h d).monotone step)
    have mark := quiet_row ok (port_source l h v d) inc
      (fun _ hh => port_threshold l h v (s.start r (by simp)) _ hh) (V++band P a b d)
    have next : Skeleton (P++[r]++T) := by simpa only [List.append_assoc,List.singleton_append]
    obtain ⟨bz,equ,w⟩ := ih (P++[r]) next (blank_add ok)
    refine ⟨bz,by simp at equ ⊢;omega,?_⟩
    have one : band (r::T) a b d=pushLine (port a b d) r::band T a b d := rfl
    rw [List.length_cons,Nat.succ_add,one,List.cons_append,step_scan,mark,dry_gap s l h u]
    have g : V++band P a b d++[pushLine (port a b d) r]=V++band (P++[r]) a b d := by
      simp [band]
    rw [List.append_assoc P [r],List.singleton_append] at w
    rw [←g] at w
    exact w

theorem scan_band (l : 1<a) (h : a<b) (u : V.length=b+d)
    (s : Skeleton T) (ok : Blank b bk) (Y : Diagram) :
    ∃ bz : Book, bz.length=bk.length+T.length ∧ scan (T.length+Y.length) V bk (band T a b d++Y) =
       scan Y.length (V++band T a b d) bz Y := by
  simpa [band] using scan_part l h u [] T s ok Y

#print axioms scan_band
end IBLP.Shift.TR.Cross
