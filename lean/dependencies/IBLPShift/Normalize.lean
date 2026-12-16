import IBLPShift.Scan

/-! Native families make the middle gap adjacent. The sorted, marked
row is reconstructed from the top of the actual output packet, so no
closure of arbitrary unscanned rows is postulated. -/
namespace IBLP.Shift
open WF030
variable {X Y U : Diagram} {r a : Line} {n t x y m i : Nat} {b : Book} {T : List Nat}

def Settled (X : Diagram) (r : Line) :=
  Kind r ∧ r.marks.Pairwise (·≤·) ∧ (1<r.period → (line X r.center).father ≤ r.pivot)

def Clean (X : Diagram) :=
  ∀ i, 0<i → i≤X.length → Settled X (line X i)

theorem Clean.kinds (h : Clean X) : Kinds X := by
  intro r w
  obtain ⟨i,g,f,e⟩ := rawMem (X:=X) (n:=0) (r:=r) (by simpa)
  rw [← e]
  exact (h i g f).1

theorem settled_move (a : Shape r n) (h : Settled X r)
    (eq : ∀ i, 0<i → i≤n → line Y i=line X i) : Settled Y r := by
  refine ⟨h.1,h.2.1,?_⟩
  intro large
  have ni : 0<r.center := Nat.lt_of_le_of_lt (Nat.zero_le _) a.pivotCenter
  have le := a.bounded (r.idxMem a.within)
  rw [eq _ ni le]
  exact h.2.2 large

theorem Clean.initial (h : Clean X) (a : Rows X) (p : Y <+: X) : Clean Y := by
  intro i l u
  rw [←lineInitial p u l]
  have v := Nat.le_trans u p.length_le
  exact settled_move (a i l v) (h i l v)
    (fun j z m => (lineInitial p (Nat.le_trans m u) z).symm)

theorem top_perm (ne : T≠[]) (n : Nat) (r : Line) :
    (native n r T T.length).pts.Perm (r.pts++T++List.range' (n+1) T.length) := by
  rw [nativeAt ne (Nat.le_refl _),member]
  simp only [decide_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,
    if_false,List.take_of_length_le (show T.length≤T.length+1 by omega)]
  exact List.mergeSort_perm _ _

theorem top_small (h : Shape (native n r T T.length) (n+T.length)) :
    ∀ x∈r.pts, x≤n := by
  by_cases z : T=[]
  · subst T;exact fun _ p => h.bounded p
  have p := top_perm z n r
  have nd := p.nodup (h.inc.imp (fun e => Nat.ne_of_lt e))
  intro t m
  have u : t∈r.pts++T := List.mem_append.mpr (.inl m)
  have w := h.bounded (p.mem_iff.mpr (List.mem_append.mpr (.inl u)))
  apply Nat.le_of_not_gt
  intro v
  exact (List.nodup_append.mp nd).2.2 _ u _ (List.mem_range'_1.mpr
    (show n+1≤t ∧ t<n+1+T.length by omega)) rfl

theorem last_of_sorted {l : List Nat} (h : l.Pairwise (·<·)) (e : n∈l)
    (b : ∀ i∈l, i≤n) : l.getLast?=some n := by
  cases q : l.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp q] at e; contradiction
  | some v =>
    obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp q
    rcases List.mem_append.mp e with p|p
    · have := (List.pairwise_append.mp h).2.2 _ p _ (List.mem_singleton_self v)
      have := b v (by simp)
      omega
    rw [List.mem_singleton.mp p]

theorem preSorted (h : Shape r n) (X : Diagram) (b : Book) :
    (markCompletion X b r).pts.Pairwise (·≤·) := by
  unfold markCompletion
  split
  · exact h.inc.imp (fun x => Nat.le_of_lt x)
  exact List.Pairwise.imp (fun e => of_decide_eq_true e)
    (List.pairwise_mergeSort (le:=fun x y : Nat => decide (x≤y))
      (by simp;omega) (by simp;omega) _)

theorem Source.prepared (z : Source r n)
    (top : Shape (native n (markCompletion X b r) T T.length) (n+T.length)) :
    Shape (markCompletion X b r) n ∧ Kind (markCompletion X b r) := by
  have h := z.sh
  have w := freeze h X b
  by_cases d : r.period=1
  · have g : markCompletion X b r = r := by
      rw [markCompletion,if_pos (by simp [z.nostar (z.kind.1 d)])]
    rw [g];exact ⟨h,z.kind⟩
  have c := w.count h
  have l := h.pos
  have p := h.posCount
  have k := z.kind.2
  have r' := w.per
  have nd := nativeTopNodup (top.inc.imp (fun e => Nat.ne_of_lt e))
  have inc : (markCompletion X b r).pts.Pairwise (·<·) :=
    ((preSorted h X b).and nd).imp fun a => Nat.lt_of_le_of_ne a.1 a.2
  have x : n∈(markCompletion X b r).pts :=
    w.pts.mem_iff.mpr (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inl (List.mem_of_getLast? h.last)))))
  exact ⟨w.shape h (by omega) inc (last_of_sorted inc x (top_small top)),by unfold Kind;omega⟩

theorem next_path (h : Rows X) (p : 0<y) (l : y≤X.length) (f : y≤m) (x : Nat) :
    let L := (inside X x m y).reverse
    ∀ i, i≤L.length →
      let b := pathAt x L y (i+1)
      0<b ∧ b≤X.length ∧ (line X b).father ≤ pathAt x L y i := by
  induction m generalizing y with
  | zero => omega
  | succ m ih =>
    dsimp only
    rw [inside]
    split
    · rename_i a
      intro i le
      have i0 : i=0 := by simpa using le
      subst i;exact ⟨p,l,a⟩
    rename_i a
    let z := (line X y).father
    let w := (inside X x m z).reverse
    have zy : z<y := (h _ p l).left
    have yp : 0<z := by change ¬z≤x at a;omega
    have d := ih yp (by omega) (by omega)
    rw [List.reverse_cons]
    intro i le
    change i≤(w++[z]).length at le
    rw [List.length_append,List.length_singleton] at le
    change 0<pathAt x (w++[z]) y (i+1) ∧ pathAt x (w++[z]) y (i+1)≤X.length ∧
      (line X (pathAt x (w++[z]) y (i+1))).father ≤ pathAt x (w++[z]) y i
    by_cases a : i≤w.length
    · have e : pathAt x (w++[z]) y (i+1) = pathAt x w z (i+1) := by
        by_cases l : i+1≤w.length
        · exact pathLeft l
        rw [show i=w.length by omega,pathEnd]
        exact pathRight x y z 0 w []
      rw [e,pathLeft a];exact d i a
    subst_vars
    rw [show i=w.length+1 by omega, pathRight x y z 1 w [], pathRight x y z 0 w []]
    exact ⟨p,l,Nat.le_refl _⟩

theorem native_settled (h : Rows X) (sh : Shape a (X.length+1)) (k : Kind a)
    (sort : a.marks.Pairwise (·≤·)) (l : i ≤ (gap X a).length)
    (newMarks : ∀ x∈a.marks, x<X.length+1)
    (pre : X <+: Y) : Settled Y (native (X.length+1) a (gap X a) i) := by
  by_cases e : a.period=1
  · have q : gap X a=[] := by simp [gap,e]
    rw [q] at l ⊢
    rw [show i=0 by simpa using l,nativeEmpty]
    exact ⟨k,sort,by omega⟩
  have g : 1<a.period := by have := sh.pos;omega
  have c : 2≤a.count := by have := sh.posCount;have:=k.2;omega
  have d := familyShape sh g c (inGap h sh)
  have lt : a.center≤X.length := Nat.le_of_lt_succ
    (sh.beforeEnd (j:=a.count) (by have:=sh.sum;omega))
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) sh.pivotCenter
  refine ⟨?_,?_,?_⟩
  · unfold Kind
    rw [d.count l]
    have := d.largeOut l
    omega
  · rw [nativeMarks _ _ l,List.pairwise_append]
    exact ⟨sort,(List.pairwise_lt_range' 1).imp (fun h => Nat.le_of_lt h),
      fun _ b _ f => Nat.le_trans (Nat.le_of_lt (newMarks _ b)) (List.mem_range'_1.mp f).1⟩
  intro _
  have u := next_path h pos lt (Nat.le_refl _) a.pivot
  have same : gap X a=(inside X a.pivot a.center a.center).reverse := by
    rw [gap,if_neg (by have:=sh.kind;have:=sh.sum;omega)]
  rw [←same] at u
  obtain ⟨p,t,v⟩ := u _ l
  rw [d.pivotAt l,d.centerAt l,lineInitial pre t p]
  exact v

end IBLP.Shift
