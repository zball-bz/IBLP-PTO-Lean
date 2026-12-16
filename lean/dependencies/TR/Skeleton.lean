import TR.Windows

/-! General form of a crossing at row 3. Underneath the first generated
A staircase, each row of the B part starts at 2 and uses at least two
sources. Thus all its star thresholds are at 3 or above. -/
namespace IBLP.Shift.TR.Cross
open WF030
def tail : ℕ → Diagram
  | 0 => [⟨1,[2,3,4],[]⟩,quad 2 3 4 5]
  | n+1 => tail n++stair n

theorem split (n : ℕ) : layers n=base++tail n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layers_next,ih,tail,List.append_assoc]

theorem tail_size (n : ℕ) : (tail n).length+4=slot (n+1) := by
  have h := layers_len n
  rw [split,List.length_append,show base.length=3 by rfl] at h
  omega

def Basic (r : Line) := r.minPt=2 ∧ 2≤r.count
theorem basic (n : ℕ) : ∀ r∈tail n, Basic r := by
  induction n with
  | zero =>
    intro r h
    simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact ⟨rfl,by decide⟩
  | succ n ih =>
    intro r h
    rcases List.mem_append.mp h with e|e
    · exact ih r e
    rw [stair,familyAll] at e
    obtain ⟨i,w,rfl⟩ := List.mem_map.mp e
    have d := (layers_road n).data (c:=2) (by decide) (slot_mono n)
    have v : i≤(trail n).length := Nat.lt_succ_iff.mp (List.mem_range.mp w)
    unfold Basic
    rw [d.minAt v,d.count v]
    exact ⟨rfl,Nat.le_add_right 2 i⟩

variable {T X : Diagram} {r : Line} {a b d i j x k : ℕ}

theorem bounds (s : Shape r i) (h : Basic r) :
    3≤r.pivot ∧ 4≤r.center := by
  have l := s.strictly (j:=0) (k:=r.count-1) (by have:=h.2;omega) (by have:=s.within;omega)
  change r.minPt < r.pivot at l
  have := h.1
  have := s.pivotCenter
  omega

theorem threshold (s : Shape r i) (h : Basic r) (w : Interior r x) : 3≤r.paired x := by
  obtain ⟨j,p,e,rfl⟩ := w
  rw [s.pairedAt (by omega)]
  have m : r.minPt < r.atN j := s.strictly p (by have:=s.within;omega)
  have := h.1
  omega

structure Skeleton (T : Diagram) : Prop where
  row : ∀ i, 0< i → i≤T.length → Source (line T i) (3+i)
  start : ∀ r∈T, Basic r
  inc : ∀ r∈T, r.marks.Pairwise (·≤·)
  fit : ∀ i, 0< i → i≤T.length → 1<(line T i).period →
      (line T ((line T i).center-3)).father ≤ (line T i).pivot

theorem line_base (p : 0< i) (T : Diagram) : line (base++T) (3+i) = line T i := by
  rw [show 3+i=base.length+1+(i-1) by change 3+i=3+1+(i-1);omega,lineApp _ _ rfl];rfl

theorem valid (n : ℕ) : Skeleton (tail n) := by
  have p : Path IBLP.D (layers n) := by
    cases n with
    | zero => exact Path.belowB
    | succ n => rw [←seed_eq];exact seed_path _
  rw [split] at p
  have s := sound030.ofPath p
  have g := clean p
  have all (i : ℕ) (u : 0< i) (v : i≤(tail n).length) :
      Source (line (tail n) i) (3+i) ∧ Settled (base++tail n) (line (tail n) i) := by
    rw [←line_base u]
    have b : 3+i ≤ (base++tail n).length := by rw [List.length_append];exact Nat.add_le_add_left v 3
    exact ⟨⟨s.rows _ (by omega) b,(s.indexed _ (by omega) b).window,(g _ (by omega) b).1⟩,
      g _ (by omega) b⟩
  refine ⟨fun _ u v => (all _ u v).1,basic n,?_,?_⟩
  · intro r e
    obtain ⟨i,u,v,f⟩ := rawMem (X:=tail n) (n:=0) (r:=r) (by simpa)
    rw [←f];exact (all _ u v).2.2.1
  intro i u v d
  have h := all _ u v
  have z := h.2.2.2 d
  have lo := (bounds h.1.sh (basic n _ (get_mem u v))).2
  rw [←line_base (by omega : 0<(line (tail n) i).center-3),
      Nat.add_sub_of_le (by omega : 3≤(line (tail n) i).center)]
  exact z

def port (a b d x : ℕ) : ℕ :=
  if x<2 then x else if x=2 then a else if x=3 then b else b+d+(x-3)
def band (T : Diagram) (a b d : ℕ) := T.map (pushLine (port a b d))

theorem port_mono (l : 1<a) (h : a<b) (d : ℕ) : StrictMono (port a b d) := by
  intro i j ij
  unfold port
  split_ifs <;> omega

theorem port_id : port 2 3 0=id := by funext i;unfold port;change _=i;split_ifs <;> omega
theorem band0 (T : Diagram) : band T 2 3 0=T := by
  have e : pushLine id=id := by funext r;simp [pushLine]
  rw [band,port_id,e,List.map_id]

theorem pushed (f : ℕ → ℕ) (r : Line) : Mapped f r (pushLine f r) := ⟨rfl,rfl⟩

theorem port_point (h : j<r.pts.length) :
    (pushLine (port a b d) r).atN j=port a b d (r.atN j) := by
  rw [Line.atN,pushLine,List.getElem?_map,List.getElem?_eq_getElem h,r.idx h];rfl

theorem port_shape (l : 1<a) (h : a<b) (s : Shape r i) (d : ℕ) :
    Shape (pushLine (port a b d) r) (port a b d i) := by
  refine ⟨s.inc.map (port a b d) (fun _ _ e => port_mono l h d e),?_,s.pos,?_,?_⟩
  · simp only [pushLine,List.getLast?_map,s.last,Option.map_some]
  · simpa only [pushLine,List.length_map] using s.len
  simpa only [pushLine,Line.count,List.length_map] using s.kind

theorem port_star (l : 1<a) (h : a<b) (s : Shape r i) (v : Interior r x) (d : ℕ) :
    (pushLine (port a b d) r).paired (port a b d x)=port a b d (r.paired x) := by
  obtain ⟨j,_,q,rfl⟩ := v
  have t : r.period+j<r.pts.length := by have:=s.sum;omega
  have c : (pushLine (port a b d) r).count = r.count := by simp [pushLine,Line.count]
  rw [s.pairedAt (by omega),←port_point t]
  have w := (port_shape l h s d).pairedAt (i:=j) (by rw [c];omega)
  rw [show (pushLine (port a b d) r).period=r.period by rfl] at w
  rw [w,port_point (by have:=s.within;omega)]

theorem port_threshold (l : 1<a) (h : a<b) (s : Source r i) (v : Basic r) (d : ℕ)
    (e : x∈(pushLine (port a b d) r).marks) :
    b ≤ (pushLine (port a b d) r).paired x := by
  obtain ⟨z,u,rfl⟩ := List.mem_map.mp e
  rw [port_star l h s.sh (s.window _ u)]
  exact (port_mono l h d).monotone (threshold s.sh v (s.window _ u))

theorem read_band (T : Diagram) (p : 0< i) :
    line (band T a b d) i=pushLine (port a b d) (line T i) ∨ T.length< i := by
  by_cases w : i≤T.length
  · left
    rw [band,line,line,List.getElem?_map,List.getElem?_eq_getElem (by omega : i-1<T.length)];rfl
  exact .inr (by omega)

#print axioms valid
#print axioms port_threshold
end IBLP.Shift.TR.Cross
