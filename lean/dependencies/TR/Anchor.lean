import TR.FullWord

/-! The fourth and first rows in the chain of five, and their univariate
analogue 03011, repeat the entire previous diagram at one chosen point. -/
namespace IBLP.Shift.TR
open WF030

def anchor (X : Diagram) (a : ℕ) := X++[hatch a (X.length+1)]

@[simp] theorem anchor_drop (X : Diagram) (a : ℕ) : (anchor X a).dropLast=X :=
  List.dropLast_concat
theorem anchor_act (X : Diagram) (a : ℕ) :
    active (anchor X a)=hatch a (X.length+1) := by simp [anchor,active]
@[simp] theorem anchor_cut (X : Diagram) (a : ℕ) : (active (anchor X a)).pivot=1 := by
  rw [anchor_act];rfl
@[simp] theorem anchor_len (X : Diagram) (a : ℕ) : (anchor X a).length=X.length+1 := by
  simp [anchor]

variable (s : Link)

theorem anchor_map :
    (active (anchor s.first s.base)).ap (anchor s.first s.base).length=s.addr := by
  funext x
  cases x with
  | zero =>
    rw [anchor_len,anchor_act];rfl
  | succ x =>
    rw [anchor_len,anchor_act]
    change (if x+1<0 then _ else if 1≤x+1 then x+1+(s.first.length+1-1) else _) = _
    rw [if_neg (by omega), if_pos (by omega),Link.succ];omega

theorem first_anchor :
    copy (anchor s.first s.base) = s.join (anchor s.first s.base) := by
  rw [copy,anchor_drop,anchor_cut,Nat.sub_self,List.drop_zero,Link.join]
  apply congrArg (s.first ++ ·)
  apply List.map_congr_left
  intro r _
  have ok (b : ℕ) :
      survives (anchor s.first s.base) (active (anchor s.first s.base)) r b = true := by
    rw [survives,anchor_cut,List.find?_eq_none.mpr (by
      intro x m
      have : 0<x := Nat.lt_of_le_of_lt (Nat.zero_le _) (chase_pos m)
      simp;omega)]
  rw [transfer,List.filter_eq_self.mpr (fun _ _ => ok _),anchor_map]
  rfl

theorem anchor_copies (g : Sound (anchor s.first s.base)) (n : ℕ) :
    (copies (anchor s.first s.base) n).dropLast=s.rep (n+1) := by
  have b := bare_of g (by rw [anchor_cut];decide)
  induction n with
  | zero => simp [copies,Link.rep,repeatFrom]
  | succ n ih =>
    have ne := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (b.all n).room)
    rw [Link.copies_tail,first_anchor,s.copies_eq b,s.drop ne,ih,s.rep_next (n+1)]

theorem anchor_expand (g : Sound (anchor s.first s.base))
    (h : Clean s.first) (n : ℕ) :
    expand (anchor s.first s.base) n = s.rep (n+1) := by
  rw [expand,anchor_copies s g,anchor_len,Nat.add_sub_cancel,anchor_drop]
  have d : s.first ++ (s.rep (n+1)).drop s.first.length = s.rep (n+1) :=
    List.prefix_iff_eq_append.mp (List.prefix_append _ _)
  have a := s.rep_rows h (n+1)
  rw [dry (by rw [d];exact a.2) (by rw [d];exact a.1),d]

theorem anchor_full (p : Path IBLP.D (anchor s.first s.base)) (n : ℕ) :
    op (anchor s.first s.base) (n+2) = s.rep (n+2) := by
  have a : Path IBLP.D s.first := p.trans (Path.ofPrefix (List.prefix_append _ _))
  rw [expand_op (by simp),anchor_expand s (sound030.ofPath p) (clean a)]

theorem anchor_lim (p : Path IBLP.D (anchor s.first s.base)) :
    R (anchor s.first s.base) = ⨆ n : ℕ, R (s.rep (n+2)) := by
  rw [expand_lim (sound030.ofPath p) (by simp)]
  simp_rw [anchor_full s p]

def U := anchor IBLP.B 5
def Broot : Link := ⟨IBLP.B,5,by decide,(sound030.ofPath Path.belowB).rows⟩
theorem U_eq : fromLimit 0 [3,0,1,1]=U := by cbv
theorem U_steps : op (op IBLP.D 1) 1=U := by cbv
theorem U_path : Path IBLP.D U :=
  U_steps ▸ (show Path IBLP.D (op (op IBLP.D 1) 1) from below_run (.here _) [1,1])
theorem U_at_zero : op U 0=IBLP.B := rfl
theorem U_at_one : op U 1=J := by cbv
theorem U_at (n : ℕ) : op U (n+2)=repeatFrom IBLP.B 5 (n+2) := anchor_full Broot U_path n
theorem U_lim : R U = ⨆ n : ℕ, R (repeatFrom IBLP.B 5 (n+2)) := anchor_lim Broot U_path
theorem U_advance : R J < R U ∧ R U < R (op IBLP.D 1) :=
  ⟨step_lt (sound030.ofPath U_path) ⟨by decide,1,U_at_one.symm⟩,
   step_lt (sound030.next 1) ⟨by decide,1,U_steps.symm⟩⟩

theorem rep_len (X : Diagram) (a n : ℕ) : (repeatFrom X a n).length=n*X.length := by
  induction n with
  | zero => simp [repeatFrom]
  | succ n ih => rw [repeatFrom,List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

theorem U_size (n : ℕ) : (op U (n+2)).length=5*(n+2) := by
  rw [U_at,rep_len,Nat.mul_comm];rfl

#print axioms anchor_full
#print axioms U_eq
#print axioms U_lim
#print axioms U_size
#print axioms U_advance
end IBLP.Shift.TR
