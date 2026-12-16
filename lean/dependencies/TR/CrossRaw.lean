import TR.Skeleton

/-! The bare copies of a control with sources 2 and 3. The two indices
a,b are the images of 2,3. e is the offset of the next anchor from b. -/
namespace IBLP.Shift.TR.Cross
open WF030

def rawGroup (T : Diagram) (a b : ℕ) : Diagram := quad 0 1 a b :: band T a b 0
def control (T : Diagram) (e a b : ℕ) : Line := ⟨3,[a,b,b+1,b+e,b+(T.length+1)],[]⟩
def layout (T U : Diagram) (e a b : ℕ) := U++rawGroup T a b++[control T e a b]
def bare (T : Diagram) (e a b : ℕ) : ℕ → Diagram
  | 0 => []
  | n+1 => rawGroup T a b ++ bare T e (b+e) (b+(T.length+1)) n

@[simp] theorem band_len (T : Diagram) (a b d : ℕ) : (band T a b d).length=T.length :=
  List.length_map _
@[simp] theorem group_len (T : Diagram) (a b : ℕ) : (rawGroup T a b).length=T.length+1 := by
  simp [rawGroup]
theorem bare_len (T : Diagram) (e a b n : ℕ) :
    (bare T e a b n).length=n*(T.length+1) := by
  induction n generalizing a b with
  | zero => simp [bare]
  | succ n ih => rw [bare,List.length_append,group_len,ih,Nat.succ_mul,Nat.add_comm]

variable {T X : Diagram} {a b d i e k x : ℕ}

theorem ctrl_pair (_eq : X.length=b+(T.length+1)) (low : a<b) :
    (control T e a b).ap X.length a=b+e := by
  rw [Line.ap,show (control T e a b).minPt=a by rfl,show (control T e a b).pivot=b by rfl,if_neg (show ¬a<a from Nat.lt_irrefl _),if_neg (not_le_of_gt low)]
  simp [control,Line.atN]

theorem ctrl_high (eq : X.length=b+(T.length+1)) (low : a<b) (p : b≤x) :
    (control T e a b).ap X.length x=x+(T.length+1) := by
  change (if x<a then _ else if b≤x then x+(X.length-b) else _)=_
  rw [if_neg (by omega),if_pos p,eq,Nat.add_sub_cancel_left]

theorem port_transfer (eq : X.length=b+(T.length+1)) (l : 1<a) (h : a<b) :
    (control T e a b).ap X.length ∘ port a b 0 =
      port (b+e) (b+(T.length+1)) 0 := by
  funext i
  rw [Function.comp_apply]
  by_cases p : i<2
  · rw [port,if_pos p,port,if_pos p]
    exact if_pos (show i<a by omega)
  by_cases m : i=2
  · subst i
    exact ctrl_pair eq h
  rw [ctrl_high eq h (by unfold port;split_ifs <;> omega)]
  unfold port;split_ifs <;> omega

theorem transfer_band (e : ℕ) (eq : X.length=b+(T.length+1)) (l : 1<a) (h : a<b)
    (s : Skeleton T) :
    (band T a b 0).map (transfer X (control T e a b)) =
       band T (b+e) (b+(T.length+1)) 0 := by
  rw [band,band,List.map_map]
  apply List.map_congr_left
  intro r w
  obtain ⟨i,u,v,f⟩ := rawMem (X:=T) (n:=0) (r:=r) (by simpa)
  have src : Source r (3+i) := f ▸ s.row i u v
  have keep (x : ℕ) (p : x ∈ (pushLine (port a b 0) r).marks) :
      survives X (control T e a b) (pushLine (port a b 0) r) x=true := by
    have z := port_threshold l h src (s.start r w) 0 p
    rw [survives,List.find?_eq_none.mpr (by
      intro y mem
      have up : b<y := Nat.lt_of_le_of_lt z (chase_pos mem)
      exact fun u => (Nat.not_lt_of_ge up.le) (of_decide_eq_true u))]
  rw [Function.comp_apply,transfer,List.filter_eq_self.mpr keep]
  simp only [pushLine,List.map_map,port_transfer eq l h]

theorem transfer_group (e : ℕ) (eq : X.length=b+(T.length+1)) (l : 1<a) (h : a<b)
    (s : Skeleton T) :
    (rawGroup T a b).map (transfer X (control T e a b)) =
       rawGroup T (b+e) (b+(T.length+1)) := by
  rw [rawGroup,List.map_cons,transfer_band e eq l h s,rawGroup]
  have g : (control T e a b).ap X.length 0=0 := if_pos (show 0<a by omega)
  have f : (control T e a b).ap X.length 1=1 := if_pos l
  congr 1
  simp only [quad,transfer,List.filter_nil,List.map_nil,List.map_cons,g,f,ctrl_pair eq h,
    ctrl_high eq h (Nat.le_refl _)]

theorem transfer_ctrl (e : ℕ) (eq : X.length=b+(T.length+1)) (h : a<b) :
    transfer X (control T e a b) (control T e a b)=
      control T e (b+e) (b+(T.length+1)) := by
  have top := ctrl_pair (e:=e) eq h
  have more {x} (w : b≤x) := ctrl_high (e:=e) eq h w
  simp only [transfer,control,List.map_cons,List.map_nil,List.filter_nil] at *
  rw [top,more (Nat.le_refl b),more (show b≤b+1 by omega),more (Nat.le_add_right b e),
    more (Nat.le_add_right b (T.length+1))]
  simp only [Line.mk.injEq,List.cons.injEq,true_and,and_true];omega

theorem layout_copy (e : ℕ) (U : Diagram) (l : 1<a) (h : a<b) (s : Skeleton T)
    (j : U.length+1=b) :
    copy (layout T U e a b) =
      layout T (U++rawGroup T a b) e (b+e) (b+(T.length+1)) := by
  have n : (layout T U e a b).length=b+(T.length+1) := by
    simp only [layout,List.length_append,List.length_singleton,group_len];omega
  have y : active (layout T U e a b)=control T e a b := by simp [layout,active]
  have z : (layout T U e a b).drop (b-1)=rawGroup T a b++[control T e a b] := by
    rw [layout,List.append_assoc];exact List.drop_left' (by omega)
  have r : (layout T U e a b).dropLast=U++rawGroup T a b := List.dropLast_concat
  rw [copy,y,show (control T e a b).pivot=b by rfl,z,r,List.map_append,List.map_singleton,
    transfer_group _ n l h s,transfer_ctrl e n h,layout]
  simp only [List.append_assoc]

theorem bare_law (s : Skeleton T) (U : Diagram) (l : 1<a) (h : a<b)
    (j : U.length+1=b) (eL : e≤T.length) (n : ℕ) :
    (copies (layout T U e a b) n).dropLast =
      U++rawGroup T a b++bare T e (b+e) (b+(T.length+1)) n := by
  induction n generalizing U a b with
  | zero => simp [copies,layout,bare]
  | succ n ih =>
    rw [Link.copies_tail,layout_copy e U l h s j,ih _ (by omega) (by omega)
      (by rw [List.length_append,group_len];omega),bare,List.append_assoc (U++rawGroup T a b)]

#print axioms bare_law
end IBLP.Shift.TR.Cross
