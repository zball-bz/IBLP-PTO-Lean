import IBLPShift.Starts
import IBLPShift.Run

/-! Each band can be widened without changing the earlier bands.
Every new q-edge has exactly the short initial row, also when the
copy index is much larger than the staircase number. -/
namespace IBLP.Shift.Bands
open WF030 Tiles Tiles.Mode

def X (n : Nat) := expand IBLP.B n
def a (n : Nat) := (X n).length
def b (n : Nat) := a n+1
def T : Nat → List Nat
  | 0 => [2,3]
  | n+1 => T n++[a n,b n]

def floor (n : Nat) := X n++family (b n) (quad 0 1 (a n) (b n)) (T n)

theorem X0 : X 0=four := rfl
theorem std (n : Nat) : Path IBLP.D (X n) := by
  cases n with
  | zero => exact F_path 0
  | succ n =>
    rw [X,←expand_op (by decide)]
    exact Path.belowB.next _ ((sound030.ofPath Path.belowB).always _)

theorem X_len (n : Nat) : a n=(n+1)*(n+2)+2 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [a,X,←expand_op (by decide),Tiles.B_rows _ (by omega)]

theorem T_len (n : Nat) : (T n).length=2*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [T,List.length_append,ih,show [a n,b n].length=2 by rfl];omega

theorem T_head (n : Nat) : (T n)[0]?=some 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [T,List.getElem?_append_left (by rw [T_len];omega),ih]

theorem more (n t : Nat) : X (n+t)= X n++(wide 0).fitted (a n) (b n) (T n) t := by
  induction n generalizing t with
  | zero => rw [Nat.zero_add,X,←F1,F_expand];rfl
  | succ n ih =>
    rw [show n.succ+t=n+(t+1) by omega,ih (t+1),fitted,← List.append_assoc,T]
    have h : X n++(wide 0).done (a n) (b n) (T n)=X (n+1) := by
      have u := ih 1
      rw [fitted,fitted,List.append_nil] at u;exact u.symm
    have l : a (n+1)=b n+1+(T n).length := by
      conv => lhs;rw [a,←h,List.length_append,done_len]
      simp only [b,a,width];omega
    have r : b (n+1)=b n+2+(T n).length := by rw [b,l];omega
    rw [h,l,r];rfl

theorem step (n : Nat) : X (n+1)=floor n++[three (a n) (b n) (a (n+1))] := by
  have h := more n 1
  rw [fitted,fitted,List.append_nil] at h
  have l : a (n+1)=b n+1+(T n).length := by
    conv => lhs; rw [a,h,List.length_append,done_len]
    simp only [b,a,width];omega
  rw [h,l,floor,List.append_assoc]
  rfl

theorem earlier (n : Nat) : X n <+: X (n+1) := by
  rw [step]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem road (n : Nat) : Road (X n) 1 (T n) (a n) := by
  induction n with
  | zero => exact F_road 0
  | succ n ih =>
    have u := fit_road (w:=wide 0) ih (show (X n).length+1=b n by rfl)
    have h := more n 1
    rw [fitted,fitted,List.append_nil] at h
    have l : a (n+1)=b n+1+(T n).length := by
      conv => lhs; rw [a,h,List.length_append,done_len]
      simp only [b,a,width];omega
    rw [h,l,T];exact u

theorem entry (n : Nat) : Qedge (X (n+1)) (a n) (b n) := by
  rw [step]
  exact ((road n).entry (c:=0) (by decide) (n:=b n) rfl).lift (List.prefix_append _ _)

theorem body (n : Nat) (i : Nat) (l : i≤(T n).length) :
    line (floor n) (b n+i)=native (b n) (quad 0 1 (a n) (b n)) (T n) i :=
  fam_line _ (n:=b n) rfl _ l

theorem family_data (n : Nat) :
    FamilyData (quad 0 1 (a n) (b n)) (b n) (T n) :=
  (road n).data (by decide) (Nat.lt_succ_self _)

theorem base_row (n : Nat) :
    line (X (n+1)) (b n) = short2 0 1 2 (a n) (b n) := by
  have l : b n≤(floor n).length := by
    rw [floor,List.length_append,fam_len];unfold b a;omega
  rw [step,lineInitial (List.prefix_append _ _) l (Nat.zero_lt_succ _)]
  have r : line (floor n) (b n)=_ := body n 0 (Nat.zero_le _)
  have f := family_data n
  have u : 0<(T n).length := by rw [T_len];omega
  have h : (T n)[0]=2 := Option.some.inj ((List.getElem?_eq_getElem u).symm.trans (T_head n))
  obtain ⟨p,z⟩ := f.gap.less f.sh f.large u
  rw [h] at z
  rw [r]
  exact line_ext p z (nativeMarks _ _ (Nat.zero_le _))

theorem blue (n : Nat) : ThreeRun (X (n+1)) (a n) (b n) := by
  refine ⟨std _,?_,entry n⟩
  change active (X (n+1))=three (a n) (b n) (a (n+1))
  rw [step,lastLine]

theorem anchor (n : Nat) : four <+: X n := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih => exact ih.trans (earlier n)

theorem start_edge (n : Nat) : Qedge (X n) 1 2 :=
  Qedge.lift (X:=four) ⟨by decide,by decide,rfl⟩ (anchor n)

theorem a_ge (n : Nat) : 4≤a n := (anchor n).length_le

def u (n i : Nat) := site (X (n+1)) i (b n)

theorem u_zero (n : Nat) : u n 0=b n := rfl
theorem u_one (n : Nat) : u n 1=a (n+1) := (blue n).first

theorem extra_point (n i m : Nat) (p : i≤m) :
    let Y := op (op IBLP.B (n+2)) (m+2)
    Qedge Y (u n i) (u n (i+1)) ∧ line Y (u n (i+1))=short2 0 1 2 (u n i) (u n (i+1)) := by
  dsimp only
  rw [expand_op (X:=IBLP.B) (by decide)]
  change Qedge (op (X (n+1)) (m+2)) _ _ ∧ line (op (X (n+1)) (m+2)) _ = _
  rw [expand_op (blue n).positive]
  have l := a_ge n
  exact ⟨(blue n).run (Nat.lt_succ_of_le p),
    (blue n).roots (base_row n) (start_edge _) (by omega) (by omega) (Nat.lt_succ_of_le p)⟩

theorem extra (n m : Nat) :
    let Y := op (op IBLP.B (n+2)) (m+2)
    Road Y (b n) ((List.range m).map fun i => u n (i+1)) (u n (m+1)) ∧
    (inner Y (b n) (u n (m+1))).length=m ∧
    ∀ i, i≤m → line Y (u n (i+1))=short2 0 1 2 (u n i) (u n (i+1)) := by
  dsimp only
  refine ⟨?_,?_,fun i p => (extra_point n i m p).2⟩
  · rw [expand_op (X:=IBLP.B) (by decide)]
    change Road (op (X (n+1)) _) _ _ _
    rw [expand_op (blue n).positive]
    exact (blue n).along m
  rw [expand_op (X:=IBLP.B) (by decide)]
  exact (blue n).long m

#print axioms extra
end IBLP.Shift.Bands
