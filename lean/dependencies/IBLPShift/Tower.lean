import IBLPShift.Consecutive
import GapBridge.TowerBounds

/-! One further two-point row generates the limit of the finite
epsilon-successor iterations. Here every equality of iBLP ranks is
derived on the actual standard domain. -/
namespace IBLP.Shift
open WF030 Ordinal OneY.PairPTO
open OmegaY.PTO OmegaY.PTO.Gap.Original
variable {X : Diagram}

def climb (X : Diagram) : ℕ → Diagram
  | 0 => X
  | n+1 => after (climb X n)

def peak (X : Diagram) := after X ++ [⟨1,[X.length+1,X.length+2],[]⟩]
theorem peak_drop (X : Diagram) : (peak X).dropLast=after X := List.dropLast_concat

theorem peak_pivot (X : Diagram) : (active (peak X)).pivot=X.length+1 := by
  simp [peak,active,Line.pivot,Line.atN,Line.count]
theorem peak_copy (l : 0<X.length) : copy (peak X)=peak (after X) := by
  let n := X.length
  let c := active (peak X)
  have ce : c=⟨1,[n+1,n+2],[]⟩ := by simp [c,peak,active,n]
  have ca : ∀ x, c.ap (peak X).length x = if n+1≤x then x+1 else x := by
    intro x
    have len : (peak X).length=n+2 := by simp [peak,after,n]
    rw [ce,len,Line.ap]
    change (if x<n+1 then x else if n+1≤x then x+(n+2-(n+1)) else _) = _
    split_ifs <;> omega
  have d : (peak X).drop n=[⟨1,[0,1,n+1],[]⟩,c] := by
    rw [ce,peak,after,List.append_assoc];exact List.drop_left
  have m : ¬n+1≤0 := by omega
  have a : ¬n+1≤1 := by unfold n;omega
  rw [copy,peak_drop,peak_pivot,Nat.add_sub_cancel,d]
  have t : transfer (peak X) c ⟨1,[0,1,n+1],[]⟩ =
      ⟨1,[0,1,n+2],[]⟩ := by simp [transfer,ca,m,a]
  have u : transfer (peak X) c c=⟨1,[n+2,n+3],[]⟩ := by
    have r : c.pts=[n+1,n+2] := by rw [ce]
    have p : c.period=1 := by rw [ce]
    have b : c.marks=[] := by rw [ce]
    simp [transfer,ca,r,p,b,show n+1≤n+2 by omega]
  change after X++[transfer (peak X) c ⟨1,[0,1,n+1],[]⟩,transfer (peak X) c c]=_
  rw [t,u]
  simp [peak,after,n]

theorem climb_length (X : Diagram) (n : ℕ) : (climb X n).length=X.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [climb,after,ih,Nat.add_assoc]

theorem peak_bare (l : 0<X.length) (n : ℕ) : copies (peak X) n=peak (climb X n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,ih,peak_copy (by rw [climb_length];omega)];rfl

theorem after_clean (a : Rows X) (h : Clean X) (l : 0<X.length) :
    Rows (after X) ∧ Clean (after X) := by
  have sh : Shape ⟨1,[0,1,X.length+1],[]⟩ (X.length+1) := by
    refine ⟨by simp;omega,by simp,by simp,by simp,.inl rfl⟩
  refine ⟨rowsPush a sh,?_⟩
  intro i p u
  have sub : X <+: after X := List.prefix_append _ _
  by_cases m : i≤X.length
  · rw [lineInitial sub m p]
    exact settled_move (a _ p m) (h _ p m) (fun _ v w => lineInitial sub (by omega) v)
  rw [after,List.length_append,List.length_singleton] at u
  rw [show i=X.length+1 by omega,show line (after X) (X.length+1)=⟨1,[0,1,X.length+1],[]⟩
    from lineApp X [⟨1,[0,1,X.length+1],[]⟩] rfl 0]
  simp [Settled,Kind,Line.count]

theorem climb_clean (a : Rows X) (h : Clean X) (l : 0<X.length) (n : ℕ) :
    Rows (climb X n) ∧ Clean (climb X n) := by
  induction n with
  | zero => exact ⟨a,h⟩
  | succ n ih => exact after_clean ih.1 ih.2 (by rw [climb_length];omega)

theorem climb_inc (X : Diagram) (n m : ℕ) (e : n≤m) : climb X n <+: climb X m := by
  induction e with
  | refl => exact List.prefix_refl _
  | @step m _ ih => exact ih.trans (List.prefix_append _ _)

theorem peak_step (a : Rows X) (h : Clean X) (l : 0<X.length) (n : ℕ) :
    op (peak X) (n+2)=climb X (n+2) := by
  have sub : after X <+: after (climb X (n+1)) := climb_inc X 1 (n+2) (by omega)
  have w := List.prefix_iff_eq_append.mp sub
  have c : Rows (after (climb X (n+1))) ∧ Clean (after (climb X (n+1))) :=
    climb_clean a h l (n+2)
  rw [expand_op (by rw [peak_pivot];omega),expand,peak_bare l,peak_drop,peak_drop,
     show (peak X).length-1=(after X).length by simp [peak]]
  rw [dry (by rw [w];exact c.2) (by rw [w];exact c.1),w];rfl

theorem head_path (p : Path IBLP.D (peak X)) : Path IBLP.D X :=
  (p.trans (Path.append _ _)).trans (Path.append _ _)

theorem climb_path (p : Path IBLP.D (peak X)) (l : 0<X.length) (n : ℕ) :
    Path IBLP.D (climb X n) := by
  match n with
  | 0 => exact head_path p
  | 1 => exact p.trans (Path.append _ _)
  | n+2 =>
    rw [←peak_step (sound030.ofPath (head_path p)).rows (clean (head_path p)) l n]
    exact p.next _ ((sound030.ofPath p).always _)

theorem climb_type (p : Path IBLP.D (peak X)) (l : 0<X.length) (n : ℕ) :
    R (climb X n)=epsilonAbove^[n] (R X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have v : 0<(climb X n).length := by rw [climb_length];omega
    rw [climb,after_eq (List.ne_nil_of_length_pos v) (climb_path p l (n+1)),ih,
      Function.iterate_succ_apply']

theorem peak_type (p : Path IBLP.D (peak X)) (l : 0<X.length) :
    R (peak X)=nextLimit (R X) := by
  apply le_antisymm
  · rw [expand_lim (sound030.ofPath p) (by rw [peak_pivot];omega)]
    apply Ordinal.iSup_le_iff.mpr
    intro n
    rw [peak_step (sound030.ofPath (head_path p)).rows (clean (head_path p)) l n,climb_type p l]
    exact le_ciSup bddAbove_of_small (n+2)
  apply Ordinal.iSup_le_iff.mpr
  intro n
  rw [←climb_type p l n]
  have e := step_lt (sound030.ofPath p)
    (Y:=op (peak X) (n+2)) ⟨by simp [peak],n+2,rfl⟩
  rw [peak_step (sound030.ofPath (head_path p)).rows (clean (head_path p)) l n] at e
  have pre := climb_inc X n (n+2) (by omega)
  by_cases v : climb X n=climb X (n+2)
  · rw [v]; exact e.le
  exact (proper_lt (sound030.ofPath (climb_path p l _)) pre v).le.trans e.le

#print axioms peak_type
end IBLP.Shift
