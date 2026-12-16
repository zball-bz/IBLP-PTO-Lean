import IBLPShift.At02

/-! F d consists of four followed by d leaves at the same parent 4.
The third unit step below 030 is the supremum of these terms. -/
namespace IBLP.Shift
open Ordinal WF030 OneY.PairPTO

def leaf (i : Nat) : Line := ⟨2,[2,3,4,5+i],[]⟩
def leaves : Nat → Diagram
  | 0 => []
  | i+1 => leaves i ++ [leaf i]

def F (d : Nat) : Diagram := four ++ leaves d
def J : Diagram := IBLP.B ++ [⟨1,[5,6],[]⟩]

theorem F0 : F 0=four := rfl
theorem F1 : F 1=IBLP.B := rfl
theorem J_eq : ones 3=J := by cbv
theorem J_path : Path IBLP.D J := J_eq ▸ below_run (.here _) (List.replicate 3 1)
theorem J_first : op J 1=F 2 := by cbv
theorem J_second : op J 2=F 2 := by cbv

theorem F_succ (n : ℕ) : F (n+1)=F n++[leaf n] := by simp [F,leaves]
theorem leaves_len (n : ℕ) : (leaves n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leaves,ih]
theorem F_len (n : ℕ) : (F n).length=4+n := by rw [F,List.length_append,leaves_len];rfl

def carry (n : ℕ) : Line := ⟨1,[5+n,6+n],[]⟩
def prior (n : ℕ) := F (n+1)++[carry n]

theorem step (n : ℕ) : copy (prior n) = prior (n+1) := by
  have a : active (prior n)=carry n := by simp [prior,active]
  have l : (prior n).length=6+n := by
    rw [prior,List.length_append,F_len,List.length_singleton];omega
  have d : (prior n).drop ((carry n).pivot-1)=[leaf n,carry n] := by
    rw [prior,F_succ,List.append_assoc]
    exact List.drop_left' (by rw [F_len];change 4+n=5+n-1;omega)
  rw [copy,a,d,show (prior n).dropLast=F (n+1) by simp [prior],show prior (n+1)=F (n+2)++[carry (n+1)] by rfl,F_succ (n+1)]
  have r : (carry n).ap (6+n) (5+n)=5+(n+1) := by
    change (if 5+n<5+n then 5+n else
      if 5+n≤5+n then 5+n+(6+n-(5+n)) else _) = _
    rw [if_neg (by omega),if_pos (by omega)];omega
  have q : (carry n).ap (6+n) (6+n)=6+(n+1) := by
    change (if 6+n<5+n then 6+n else
      if 5+n≤6+n then 6+n+(6+n-(5+n)) else _) = _
    rw [if_neg (by omega),if_pos (by omega)];omega
  have u (x : ℕ) (h : x<5+n) : (carry n).ap (6+n) x=x := if_pos h
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  have e1 : transfer (prior n) (carry n) (leaf n) = leaf (n+1) := by
    simp only [transfer,leaf,l,List.map_cons,List.map_nil,List.filter_nil,r,
      u 2 (by omega),u 3 (by omega),u 4 (by omega)]
  have e2 : transfer (prior n) (carry n) (carry n)=carry (n+1) := by
    rw [transfer,l]
    change Line.mk 1 ([5+n,6+n].map ((carry n).ap (6+n))) [] = _
    simp only [List.map_cons,List.map_nil,r,q];rfl
  rw [e1,e2]

theorem J_copies (n : ℕ) : copies J n=prior n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,step]

theorem leaf_prior (n : ℕ) : four <+: F n := List.prefix_append _ _

theorem clean_leaves (n : ℕ) : Clean (F n) ∧ Rows (F n) := by
  induction n with
  | zero =>
    have a : four <+: IBLP.D := by exact ⟨_,rfl⟩
    exact ⟨cleanD.initial sound030.rows a,(sound030.prefix a).rows⟩
  | succ n ih =>
    rw [F_succ]
    have e : Shape (leaf n) ((F n).length+1) := by
      rw [F_len,show 4+n+1=5+n by omega]
      refine ⟨?_,by simp [leaf],by simp [leaf],by simp [leaf],.inr (.inl rfl)⟩
      simp [leaf];omega
    have w : Rows (F n++[leaf n]) := rowsPush ih.2 e
    refine ⟨?_,w⟩
    intro i p t
    have sub : F n <+: F n++[leaf n] := List.prefix_append _ _
    by_cases d : i≤(F n).length
    · rw [lineInitial sub d p]
      exact settled_move (ih.2 i p d) (ih.1 i p d)
        (fun _ l a => lineInitial sub (by omega) l)
    rw [List.length_append,List.length_singleton] at t
    rw [show i=(F n).length+1+0 by omega,lineApp _ _ rfl]
    change Settled (F n++[leaf n]) (leaf n)
    refine ⟨⟨by simp [leaf],by simp [leaf,Line.count]⟩,by simp [leaf],?_⟩
    intro _
    change (line _ 4).father≤3
    rw [lineInitial ((leaf_prior n).trans sub) (by decide) (by decide)]
    decide

theorem J_expand (n : ℕ) : expand J n = F (n+1) := by
  have d : IBLP.B <+: F (n+1) := by
    induction n with
    | zero => exact List.prefix_refl _
    | succ n ih => rw [F_succ (n+1)];exact ih.trans (List.prefix_append _ _)
  have eq := List.prefix_iff_eq_append.mp d
  have h := clean_leaves (n+1)
  rw [expand,J_copies,prior,List.dropLast_concat,show J.dropLast=IBLP.B by rfl,
    show J.length-1=IBLP.B.length by rfl]
  rw [dry (by rw [eq];exact h.1) (by rw [eq];exact h.2),eq]

theorem J_full (n : ℕ) : op J (n+2) = F (n+2) := by
  rw [expand_op (by decide),J_expand]

theorem F_path (n : ℕ) : Path IBLP.D (F n) := by
  match n with
  | 0 => exact Path.belowB.trans (Path.append _ _)
  | 1 => exact Path.belowB
  | n+2 => rw [← J_full];exact J_path.next _ ((sound030.ofPath J_path).always _)

theorem J_sup : R J = ⨆ n, R (F (n+2)) := by
  rw [expand_lim (sound030.ofPath J_path) (by decide)]
  exact iSup_congr fun n => congrArg _ (J_full n)

theorem F_mono : StrictMono (fun d => R (F d)) := by
  apply strictMono_nat_of_lt_succ
  intro d
  apply proper_lt (sound030.ofPath (F_path _))
  · rw [F_succ];exact List.prefix_append _ _
  · intro e; have := congrArg List.length e;rw [F_len,F_len] at this;omega

#print axioms F_mono
#print axioms J_sup
end IBLP.Shift
