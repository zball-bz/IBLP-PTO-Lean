import IBLPShift.Seeds

/-! The eight same-width steps from one more sibling work at every
prefix beginning with four. Only the terminal row number varies. -/
namespace IBLP.Shift
open WF030 OneY.PairPTO
variable {X : Diagram} {C r y : Line}

def basic (C : Line) (u : Nat) :=
  let r := line four C.pivot
  Line.mk r.period (r.pts.map (C.ap u)) []

theorem first_rule (pre : four <+: X) (s : Sound (X++[C])) (p : 0<C.pivot) (l : C.pivot≤4)
    (w : basic C (X.length+1)=r)
    (m : ∃ t, family (X.length+1) r (gap X r) = y::t) :
    op (X++[C]) 1=X++[y] := by
  let T := X++[C]
  have ta : active T = C := by simp [active,T]
  have td : T.dropLast=X := List.dropLast_concat
  have tl : T.length=X.length+1 := by simp [T]
  have ready : Ready T := s.ready (by rw [ta];exact p)
  have root : rootLine T=line four C.pivot := by
    rw [rootLine,ta,lineInitial (X:=four) (Y:=T)
      (pre.trans (List.prefix_append _ _)) l p]
  have none : (line four C.pivot).marks=[] := by
    have d : C.pivot=1 ∨ C.pivot=2 ∨ C.pivot=3 ∨ C.pivot=4 := by omega
    rcases d with d|d|d|d <;> rw [d] <;> rfl
  have e : replacement T=r := by
    rw [replacement,root,ta,transfer,none,List.filter_nil,List.map_nil,tl];exact w
  obtain ⟨u,copy_eq⟩ := ready.start
  rw [td,e] at copy_eq
  have rn : r.marks=[] := by rw [←w];rfl
  have comp : markCompletion X (List.replicate (T.length-1) []) r=r := by
    rw [markCompletion,if_pos (by simp [rn])]
  obtain ⟨t,f⟩ := m
  have out : (X++[y]) <+: expand T 1 := by
    rw [expand,show copies T 1=copy T by rfl,copy_eq,td]
    have src : (X++r::u).drop (T.length-1)=r::u := by rw [tl,Nat.add_sub_cancel,List.drop_left]
    simp only [src,List.length_cons,scan,comp,f]
    apply List.IsPrefix.trans (l₂:=X++y::t) _ (scanPrior ..)
    exact ⟨t,by simp⟩
  obtain ⟨u,a⟩ := out
  change op T 1=_
  rw [op,if_neg (by have:=ready.1;omega),if_pos rfl,←a]
  have n : (X++[y]).length=T.length := by simp [tl]
  rw [← n,List.take_left]

theorem one_more {X Y Z : Diagram} (n : Nat) (e : op X 1=Y)
    (a : run op Y (List.replicate n 1)=Z) :
    run op X (List.replicate (n+1) 1)=Z := by
  rw [run,List.replicate_succ,List.foldl_cons,e]; exact a

set_option maxHeartbeats 300000 in
theorem seven (pre : four <+: X) (s : Sound (X++[⟨2,[2,3,4,X.length+1],[]⟩])) :
    run op (X++[⟨2,[2,3,4,X.length+1],[]⟩]) (List.replicate 7 1)=X++[⟨1,[2,X.length+1],[]⟩] := by
  let n := X.length+1
  have hn : 4<n := Nat.lt_succ_of_le pre.length_le
  have a : line X 4=⟨1,[2,3,4],[]⟩ := lineInitial pre (by decide) (by decide)
  have b : line X 3=⟨2,[0,1,2,3],[]⟩ := lineInitial pre (by decide) (by decide)
  have c : line X 2=⟨1,[0,1,2],[]⟩ := lineInitial pre (by decide) (by decide)
  have g4 : gap X ⟨2,[0,1,4,n],[]⟩=[2,3] := by
    change (inside X 1 4 4).reverse=_
    rw [inside,a];change (3::inside X 1 3 3).reverse=_
    rw [inside,b];change (3::2::inside X 1 2 2).reverse=_
    rw [inside,c];rfl
  have g3 : gap X ⟨2,[0,1,3,n],[]⟩=[2] := by
    change (inside X 1 3 3).reverse=_
    rw [inside,b];change (2::inside X 1 2 2).reverse=_
    rw [inside,c];rfl
  have g2 : gap X ⟨2,[0,1,2,n],[]⟩=[] := by
    change (inside X 1 2 2).reverse=_
    rw [inside,c];rfl
  have m4 : member n ⟨2,[0,1,4,n],[]⟩ [2,3] 0 = ⟨3,[0,1,2,4,n],[]⟩ := by
    have d : ordered [0,1,4,n,2]=[0,1,2,4,n] := by
      apply orderedUnique
      · exact List.Perm.cons 0 (List.Perm.cons 1
          ((List.perm_append_comm (l₁:=[4,n]) (l₂:=[2]))))
      simp;omega
    change Line.mk 3 (ordered [0,1,4,n,2]) []=_
    rw [d]
  have m3 : member n ⟨2,[0,1,3,n],[]⟩ [2] 0 = ⟨3,[0,1,2,3,n],[]⟩ := by
    have d : ordered [0,1,3,n,2]=[0,1,2,3,n] := by
      apply orderedUnique
      · exact List.Perm.cons 0 (List.Perm.cons 1
          ((List.perm_append_comm (l₁:=[3,n]) (l₂:=[2]))))
      simp;omega
    change Line.mk 3 (ordered [0,1,3,n,2]) []=_
    rw [d]
  have e0 : op (X++[⟨2,[2,3,4,n],[]⟩]) 1=X++[⟨3,[0,1,2,4,n],[]⟩] := by
    refine first_rule pre s (r:=⟨2,[0,1,4,n],[]⟩) (by exact Nat.zero_lt_succ _) (by change 3≤4; decide) ?_ ?_
    · change Line.mk 2 [0,1,4,(3+(X.length+1-3))] [] = _
      rw [show 3+(X.length+1-3)=n by unfold n;omega]
    rw [g4,←m4]
    exact ⟨_,rfl⟩
  have s1 := s.next 1
  rw [e0] at s1
  have e1 : op (X++[⟨3,[0,1,2,4,n],[]⟩]) 1=X++[⟨1,[4,n],[]⟩] := by
    refine first_rule pre s1 (r:=⟨1,[4,n],[]⟩) (by exact Nat.zero_lt_succ _) (by change 1≤4; decide) ?_ ?_
    · change Line.mk 1 [4,(1+(X.length+1-1))] [] = _
      rw [show 1+(X.length+1-1)=n by unfold n;omega]
    exact ⟨[],rfl⟩
  have s2 := s1.next 1
  rw [e1] at s2
  have e2 : op (X++[⟨1,[4,n],[]⟩]) 1=X++[⟨1,[2,3,n],[]⟩] := by
    refine first_rule pre s2 (r:=⟨1,[2,3,n],[]⟩) (by exact Nat.zero_lt_succ _) (by change 4≤4; decide) ?_ ?_
    · change Line.mk 1 [2,3,(4+(X.length+1-4))] [] = _
      rw [show 4+(X.length+1-4)=n by unfold n;omega]
    exact ⟨[],rfl⟩
  have s3 := s2.next 1
  rw [e2] at s3
  have e3 : op (X++[⟨1,[2,3,n],[]⟩]) 1=X++[⟨3,[0,1,2,3,n],[]⟩] := by
    refine first_rule pre s3 (r:=⟨2,[0,1,3,n],[]⟩) (by exact Nat.zero_lt_succ _) (by change 3≤4; decide) ?_ ?_
    · change Line.mk 2 [0,1,3,(3+(X.length+1-3))] [] = _
      rw [show 3+(X.length+1-3)=n by unfold n;omega]
    rw [g3,←m3]
    exact ⟨_,rfl⟩
  have s4 := s3.next 1
  rw [e3] at s4
  have e4 : op (X++[⟨3,[0,1,2,3,n],[]⟩]) 1=X++[⟨1,[3,n],[]⟩] := by
    refine first_rule pre s4 (r:=⟨1,[3,n],[]⟩) (by exact Nat.zero_lt_succ _) (by change 1≤4; decide) ?_ ?_
    · change Line.mk 1 [3,(1+(X.length+1-1))] [] = _
      rw [show 1+(X.length+1-1)=n by unfold n;omega]
    exact ⟨[],rfl⟩
  have s5 := s4.next 1
  rw [e4] at s5
  have e5 : op (X++[⟨1,[3,n],[]⟩]) 1=X++[⟨2,[0,1,2,n],[]⟩] := by
    refine first_rule pre s5 (r:=⟨2,[0,1,2,n],[]⟩) (by exact Nat.zero_lt_succ _) (by change 3≤4; decide) ?_ ?_
    · change Line.mk 2 [0,1,2,(3+(X.length+1-3))] [] = _
      rw [show 3+(X.length+1-3)=n by unfold n;omega]
    rw [g2];exact ⟨[],rfl⟩
  have s6 := s5.next 1
  rw [e5] at s6
  have e6 : op (X++[⟨2,[0,1,2,n],[]⟩]) 1=X++[⟨1,[2,n],[]⟩] := by
    refine first_rule pre s6 (r:=⟨1,[2,n],[]⟩) (by exact Nat.zero_lt_succ _) (by change 1≤4; decide) ?_ ?_
    · change Line.mk 1 [2,(1+(X.length+1-1))] [] = _
      rw [show 1+(X.length+1-1)=n by unfold n;omega]
    exact ⟨[],rfl⟩
  apply one_more 6 e0
  apply one_more 5 e1
  apply one_more 4 e2
  apply one_more 3 e3
  apply one_more 2 e4
  apply one_more 1 e5
  apply one_more 0 e6
  rfl

theorem eight (pre : four <+: X) (s : Sound (X++[⟨2,[2,3,4,X.length+1],[]⟩])) :
    run op (X++[⟨2,[2,3,4,X.length+1],[]⟩]) (List.replicate 8 1)=after X := by
  have v := seven pre s
  have g : Sound (X++[⟨1,[2,X.length+1],[]⟩]) := by
    rw [←v];exact s.ofPath (s.paths.mp ⟨_,rfl⟩)
  have e : op (X++[⟨1,[2,X.length+1],[]⟩]) 1=after X := by
    refine first_rule pre g (r:=⟨1,[0,1,X.length+1],[]⟩)
      (by exact Nat.zero_lt_succ _) (by change 2≤4;decide) ?_ ?_
    · change Line.mk 1 [0,1,(2+(X.length+1-2))] [] = _
      have a : 4≤X.length := pre.length_le
      rw [show 2+(X.length+1-2)=X.length+1 by omega]
    exact ⟨[],rfl⟩
  rw [show List.replicate 8 1 = List.replicate 7 1 ++ [1] by decide,run,List.foldl_append]
  unfold run at v
  rw [v,List.foldl_cons,List.foldl_nil,e]

#print axioms seven
#print axioms eight
end IBLP.Shift
