import IBLPShift.FitTiles
import IBLPShift.Seeds

/-! The exact output, including the intermediate rows and the stars
of every staircase. The numeral t in the statements is h-1. -/
namespace IBLP.Shift.Tiles
open WF030 Mode

def root2 : Diagram := [⟨1,[0,1],[]⟩,⟨1,[0,1,2],[]⟩]
theorem twigs_eq (d : Nat) : twigs 2 3 4 d=leaves d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [twigs,leaves,ih];rfl

theorem F_pack (d : Nat) : F (d+1) = (wide d).pack root2 2 3 := by
  rw [F_succ,F,pack,tile,more,twigs_eq]
  have : leaf d=(wide d).ctrl 2 3 := by
    unfold leaf ctrl quad
    rw [show 5+d=3+(d+2) by omega]
  rw [this]
  rfl

theorem F_dry (d t : Nat) :
    (copies (F (d+1)) t).dropLast = F d++(wide d).raw 4 (5+d) t := by
  rw [F_pack,raw_drop _ (by change 1<2;decide) (by decide) (by decide),tile,more,twigs_eq,
    middle,width,show 3+(d+2)=5+d by omega]
  rfl

theorem A_dry (t : Nat) :
    (copies four t).dropLast = base++(narrow 0).raw 3 4 t :=
  raw_drop (w:=narrow 0) (a:=2) (b:=3) root2 (by decide) (by decide) (by decide) t

theorem D_dry (t : Nat) :
    (copies IBLP.D t).dropLast = IBLP.B++(narrow 2).raw 5 6 t :=
  raw_drop (w:=narrow 2) (a:=4) (b:=5) four (by decide) (by decide) (by decide) t

theorem F_road (d : Nat) : Road (F d) 1 [2,3] 4 := by
  have p : Road four 1 [2,3] 4 :=
    Road.more (Road.more (Road.last (a:=1) (b:=2) ⟨by decide,by decide,rfl⟩)
      (z:=3) ⟨by decide,by decide,rfl⟩) (z:=4) ⟨by decide,by decide,rfl⟩
  exact p.lift (leaf_prior d)

theorem A_road : Road base 1 [2] 3 :=
  Road.more (Road.last (a:=1) (b:=2) ⟨by decide,by decide,rfl⟩)
    (z:=3) ⟨by decide,by decide,rfl⟩

theorem D_road : Road IBLP.B 3 [4] 5 :=
  Road.more (Road.last (a:=3) (b:=4) ⟨by decide,by decide,rfl⟩)
    (z:=5) ⟨by decide,by decide,rfl⟩

theorem F_expand (d t : Nat) :
    expand (F (d+1)) t = F d++(wide d).fitted 4 (5+d) [2,3] t := by
  have dl : (F (d+1)).dropLast=F d := by rw [F_succ,List.dropLast_concat]
  have h : (F (d+1)).length-1=(F d).length := by rw [F_len,F_len];omega
  rw [expand,F_dry,dl,h,List.drop_left]
  exact fit_scan (w:=wide d) (F_road d) (by rw [F_len];omega) _ t

theorem A_expand (t : Nat) :
    expand four t = base++(narrow 0).fitted 3 4 [2] t := by
  rw [expand,A_dry,show four.length-1=base.length by rfl,List.drop_left]
  exact fit_scan (w:=narrow 0) A_road rfl _ t

theorem D_expand (t : Nat) :
    expand IBLP.D t = IBLP.B++(narrow 2).fitted 5 6 [4] t := by
  rw [expand,D_dry,show IBLP.D.length-1=IBLP.B.length by rfl,List.drop_left]
  exact fit_scan (w:=narrow 2) D_road rfl _ t

theorem F_op (d n : Nat) :
    op (F (d+1)) (n+2) = F d++(wide d).fitted 4 (5+d) [2,3] (n+1) := by
  rw [expand_op (by rw [F_succ];simp [active];exact Nat.zero_lt_succ 2),F_expand]

theorem A_op (n : Nat) :
    op four (n+2) = base++(narrow 0).fitted 3 4 [2] (n+1) := by
  rw [expand_op (by decide),A_expand]

theorem B_op (n : Nat) :
    op IBLP.B (n+2) = four++(wide 0).fitted 4 5 [2,3] (n+1) :=
  F_op 0 n

theorem D_op (n : Nat) :
    op IBLP.D (n+2) = IBLP.B++(narrow 2).fitted 5 6 [4] (n+1) := by
  rw [expand_op (by decide),D_expand]

theorem F_rows (d h : Nat) (u : 2≤h) :
    (op (F (d+1)) h).length=h*(h+1)+2+h*d := by
  obtain ⟨n,rfl⟩ : ∃ n, h=n+2 := ⟨h-2,by omega⟩
  rw [F_op,List.length_append,F_len]
  have e := fitted_len (wide d) 4 (5+d) [2,3] (n+1)
  simp only [width,speed,List.length_cons,List.length_nil,Nat.succ_sub_one,
    Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at e ⊢
  omega

theorem B_rows (h : Nat) (u : 2≤h) : (op IBLP.B h).length=h*(h+1)+2 := by
  have s := F_rows 0 h u
  rwa [F1,Nat.mul_zero, Nat.add_zero] at s

theorem A_rows (h : Nat) (u : 2≤h) : 2*(op four h).length=h*(h+1)+4 := by
  obtain ⟨n,rfl⟩ : ∃ n, h=n+2 := ⟨h-2,by omega⟩
  rw [A_op,List.length_append,show base.length=3 by rfl]
  have e := fitted_len (narrow 0) 3 4 [2] (n+1)
  simp only [width,speed,List.length_cons,List.length_nil,Nat.succ_sub_one,
    Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at e ⊢
  omega

theorem D_rows (h : Nat) (u : 2≤h) : 2*(op IBLP.D h).length=h*(h+1)+8 := by
  obtain ⟨n,rfl⟩ : ∃ n, h=n+2 := ⟨h-2,by omega⟩
  rw [D_op,List.length_append,show IBLP.B.length=5 by rfl]
  have e := fitted_len (narrow 2) 5 6 [4] (n+1)
  simp only [width,speed,List.length_cons,List.length_nil,Nat.succ_sub_one,
    Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at e ⊢
  omega

#print axioms F_op
#print axioms D_op
#print axioms A_op
#print axioms F_rows
end IBLP.Shift.Tiles
