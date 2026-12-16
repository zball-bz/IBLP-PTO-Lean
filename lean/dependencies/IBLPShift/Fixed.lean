import IBLPShift.Descent

/-! The seeds are epsilon numbers in their own right. A longer positive
expansion has a prefix which can descend to the epsilon extension of a
given shorter one. This does not use a calibration by a Y system. -/
namespace IBLP.Shift
open WF030 OneY.PairPTO Ordinal
open scoped Ordinal
variable {X Y U : Diagram} {r : Line} {n j m : Nat} {b : Book}

def Wide (X : Diagram) := ∀ r∈X, 2≤r.count
theorem Many.prefix (h : Many X) (p : Y <+: X) : Many Y := by
  intro i l u
  rw [←lineInitial p u (by omega)]
  exact h _ l (Nat.le_trans u p.length_le)

theorem Many.more (h : Many X) (v : Wide Y) : Many (X++Y) := by
  intro j l t
  by_cases a : j≤X.length
  · rw [lineInitial (List.prefix_append _ _) a (by omega)];exact h j l a
  rw [List.length_append] at t
  rw [line,List.getElem?_append_right (by omega),List.getElem?_eq_getElem (by omega),
    Option.getD_some]
  exact v _ (List.getElem_mem _)

theorem wide_copy (g : Many X) (p : 1<(active X).pivot) : Many (copy X) := by
  apply Many.more (g.prefix (List.dropLast_prefix _))
  intro _ a
  obtain ⟨r,v,rfl⟩ := List.mem_map.mp a
  obtain ⟨i,l,t,rfl⟩ := rawMem v
  rw [transferCount]; exact g _ (by omega) t

theorem wide_all (f : Frame X) (g : Many X) (p : 1<(active X).pivot) (n : Nat) :
    Many (copies X n) ∧ 1<(active (copies X n)).pivot := by
  induction n with
  | zero => exact ⟨g,p⟩
  | succ n ih =>
    refine ⟨wide_copy ih.1 ih.2,?_⟩
    rw [copies,(f.each n).ready.nextPivot (f.each n).ctrl]
    exact ih.2.trans (f.each n).room

theorem wide_src (f : Frame X) (g : Many X) (p : 1<(active X).pivot) (n : Nat) :
    Wide ((copies X n).dropLast.drop (X.length-1)) := by
  intro r a
  obtain ⟨i,l,t,rfl⟩ := rawMem a
  have v := f.room
  exact (wide_all f g p n).1.prefix (List.dropLast_prefix _) _ (by omega) t

theorem wide_rem (v : Wide (r::U)) (n : Nat) (T : List Nat) :
    Wide (remainder n T U) := by
  unfold remainder
  split
  · exact fun t m => v t (List.mem_cons_of_mem _ m)
  intro t m
  obtain ⟨q,w,rfl⟩ := List.mem_map.mp m
  simpa [Line.count,raiseAfter] using (show 2≤q.count from v q (List.mem_cons_of_mem _ w))

theorem wide_group (a : Source r (X.length+1)) (v : 2≤r.count)
    (s : Sound (X++family (X.length+1) (markCompletion X b r)
       (gap X (markCompletion X b r)))) :
    Wide (family (X.length+1) (markCompletion X b r) (gap X (markCompletion X b r))) := by
  let z := markCompletion X b r
  let t := gap X z
  let P := family (X.length+1) z t
  have size : (X++P).length=X.length+(t.length+1) := by
    unfold P;rw [List.length_append,family_length]
  have top : Shape (native (X.length+1) z t t.length) (X.length+1+t.length) := by
    rw [←packet_line];apply s.rows;omega
    change _ ≤ (X++P).length;omega
  obtain ⟨sh,_⟩ := a.prepared top
  have c : 2≤z.count := by
    unfold z;rw [(freeze a.sh X b).count a.sh];omega
  have e : Wide P := by
    by_cases t0 : t=[]
    · unfold P;rw [t0]
      intro y p
      change y∈[z] at p
      rw [List.mem_singleton.mp p];exact c
    have pp : 1<z.period := by
      by_cases d : z.period=1
      · exact (t0 (by simp [t,gap,d])).elim
      have := sh.pos;change 0<z.period at this;omega
    have o := (s.prefix (List.prefix_append _ _)).rows
    have d := familyShape sh pp c (inGap o sh)
    intro y m
    obtain ⟨i,h,g⟩ := List.mem_iff_getElem.mp m
    have l : i≤t.length := by unfold P at h;rw [family_length] at h;omega
    have eq : native (X.length+1) z t i=y := by
      change P[i]?.getD default=y
      rw [List.getElem?_eq_getElem h,g];rfl
    rw [←eq,d.count l];exact Nat.le_trans c (Nat.le_add_right _ _)
  exact e

theorem wide_scan (h : Many X) (u : Suffix X.length U) (v : Wide U)
    (s : Sound (scan n X b U)) : Many (scan n X b U) := by
  induction n generalizing X b U with
  | zero => exact h
  | succ n ih =>
    cases U with
    | nil => exact h
    | cons r t =>
      rw [step_scan] at s ⊢
      exact ih (h.more (wide_group u.hd (v _ (by simp)) (s.prefix (scanPrior ..)))) u.step
        (wide_rem v _ _) s

theorem wide_step (h : Sound X) (d : Clean X) (g : Many X) (p : 1<(active X).pivot)
    (n : ℕ) : Many (op X (n+2)) := by
  have a : 0<(active X).pivot := by omega
  rw [expand_op a]
  exact wide_scan (g.prefix (List.dropLast_prefix _)) (originals h d.kinds a _)
    (wide_src (bare_of h a).toFrame g p _) (expand_sound h a _)

theorem next_inside {T : Diagram} (f : Path IBLP.D T) (h : Many T)
    (p : X <+: T) (l : 0<X.length) (lt : X.length<T.length) : Path T (after X) := by
  obtain ⟨w,rfl⟩ := p
  cases w with
  | nil => simp at lt
  | cons a w =>
    have pre : X++[a] <+: X++a::w := ⟨w,by simp⟩
    have t := f.trans (Path.ofPrefix pre)
    have k := h.prefix pre
    have big := k (X.length+1) (by omega) (by simp)
    rw [show line (X++[a]) (X.length+1)=a from lineApp X _ rfl 0] at big
    exact (Path.ofPrefix pre).trans (to_after (sound030.ofPath t) (clean t)
      (h.prefix (List.prefix_append _ _)) (.inl big))

theorem lower_step (p : Path IBLP.D X) (g : Many X) (v : 1<(active X).pivot) (n : ℕ) :
    epsilonAbove (R (op X (n+2))) < R X := by
  have h := sound030.ofPath p
  have z : 0<(active X).pivot := by omega
  have f := bare_of h z
  have sz (k : ℕ) : X.length-1+(k+1)≤(op X (k+2)).length := by
    rw [expand_op z];exact f.ready.sizeExpand f.ctrl _
  let Y := op X (n+2)
  let m := Y.length+n+2
  let T := op X (m+2)
  have a : 0<Y.length := by unfold Y;have:=sz n;omega
  have w : Path IBLP.D T := p.next _ (h.always _)
  have t : Path T (after Y) :=
    next_inside w (wide_step h (clean p) g v m) (h.nested (by unfold m;omega)) a
      (by unfold T;have:=sz m;unfold m at *;omega)
  rw [←after_eq (List.ne_nil_of_length_pos a) (w.trans t)]
  have u : R T<R X := step_lt h ⟨List.ne_nil_of_length_pos f.ne,m+2,rfl⟩
  rcases pathCases t with e|l
  · rw [←e];exact u
  exact (des_lt (sound030.ofPath w) l).trans u

theorem closed_rank (p : Path IBLP.D X) (g : Many X) (v : 1<(active X).pivot) :
    ω ^ R X=R X := by
  have h := sound030.ofPath p
  refine le_antisymm ?_ (isNormal_opow one_lt_omega0).strictMono.le_apply
  conv => lhs;rw [expand_lim h (by omega),(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have t := lower_step p g v n
  exact (opow_le_opow_right omega0_pos (epsilonAbove_lt _).le).trans
    ((epsilonAbove_fixed _).trans_le t.le)

theorem F_many (d : ℕ) : Many (F d) := by
  induction d with
  | zero =>
    intro i a b
    change i≤4 at b
    rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl <;> decide
  | succ d ih =>
    rw [F_succ]; apply ih.more
    intro r m
    rw [List.mem_singleton.mp m]; exact Nat.le_refl _

theorem F_pivot (d : ℕ) : (active (F d)).pivot=3 := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [F_succ,show active (F d++[leaf d])=leaf d by simp [active]]
    rfl

theorem F_fixed (d : ℕ) : ω ^ R (F d)=R (F d) :=
  closed_rank (F_path d) (F_many d) (by rw [F_pivot];decide)

#print axioms F_fixed
#print axioms lower_step
end IBLP.Shift
