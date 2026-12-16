import Weak.Pin
import IBLPShift.BandStart

/-! The first row after the sparse prefixes. For index n, r=n+1
in the paper. Only the claims about the physical iBLP rule, and
deductions conditional on supplied ordinal bounds, are made here. -/
namespace IBLP.Shift.Weak
open WF030 IBLP.Shift.Bands
def joint (n : ℕ) := TR.anchor (X n) (a n)

theorem sparse (n : ℕ) : op IBLP.B (n+2) = X (n+1) := expand_op (by decide) n

theorem small_cases : fromLimit 0 [1]=X 0 ∧ fromLimit 0 [2,1]=joint 0 ∧
    op IBLP.B 1=joint 0 ∧ op (joint 0) 0=X 0 := by
  cbv
  exact ⟨rfl,rfl⟩

theorem longer (n : ℕ) : a (n+1)=a n+(2*n+4) := by
  rw [X_len,X_len]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem first (n : ℕ) : joint n <+: X (n+1) := by
  have h : a n<(X (n+1)).length := (Bands.entry n).bound
  have A := base_row n
  rw [b,line,Nat.add_sub_cancel,List.getElem?_eq_getElem h,Option.getD_some] at A
  apply List.prefix_iff_eq_take.mpr
  rw [joint,TR.anchor_len]
  change _ = List.take (a n+1) _
  have left : X n=List.take (a n) (X (n+1)) := List.prefix_iff_eq_take.mp (earlier n)
  rw [List.take_succ_eq_append_getElem h,←left,A]
  rfl

theorem address (n : ℕ) :
    TR.zeros (op IBLP.B (n+2)) (2*n+3) = joint n := by
  rw [sparse]
  obtain ⟨L,h⟩ := first n
  have u : L.length=2*n+3 := by
    have g := longer n
    change (X (n+1)).length=(X n).length+(2*n+4) at g
    rw [←h,joint,List.length_append,TR.anchor_len] at g
    omega
  rw [←h,←u,TR.trim]

theorem position (n : ℕ) : Path IBLP.D (joint n) :=
  (std (n+1)).trans (Path.ofPrefix (first n))
theorem size_joint (n : ℕ) : (joint n).length=(n+1)*(n+2)+3 := by
  rw [joint,TR.anchor_len];exact congrArg (·+1) (X_len n)

theorem rises_one (n : ℕ) :
    R (X n)<R (joint n) ∧ R (joint n)<R (X (n+1)) := by
  have h : (joint n).length=a n+1 := TR.anchor_len _ _
  have z := longer n
  refine ⟨proper_lt (sound030.ofPath (position n)) (List.prefix_append _ _) ?_,
     proper_lt (sound030.ofPath (std _)) (first n) ?_⟩
  · intro u
    have t := congrArg List.length u
    change a n=(joint n).length at t
    omega
  · intro u
    have t := congrArg List.length u
    change (joint n).length=a (n+1) at t
    omega

def jointBase (n : ℕ) : Link := ⟨X n,a n,le_rfl,(sound030.ofPath (std n)).rows⟩

theorem join_all (n m : ℕ) :
    op (joint n) (m+2)=repeatFrom (X n) (a n) (m+2) :=
  TR.anchor_full (jointBase n) (position n) _
theorem join_len (n m : ℕ) :
    (op (joint n) (m+2)).length=(m+2)*((n+1)*(n+2)+2) := by
  rw [join_all,TR.rep_len]
  exact congrArg ((m+2)*·) (X_len n)
theorem join_lub (n : ℕ) :
    R (joint n)=⨆ m : ℕ, R (repeatFrom (X n) (a n) (m+2)) :=
  TR.anchor_lim (jointBase n) (position n)

theorem join_pin (n : ℕ) (α : Ordinal.{0})
    (lower : R (joint n)<α) (upper : α<R IBLP.B) :
    ∃! Y, Path IBLP.D Y ∧ R Y=α ∧ joint n <+: Y ∧ (n+1)*(n+2)+3<Y.length := by
  obtain ⟨Y,p,_,e⟩ := strict_path Path.belowB upper
  have lo : R (joint n)<R Y := lower.trans_eq e.symm
  have pre : joint n <+: Y := by
    rcases le_or_gt (R (X (n+1))) (R Y) with l|l
    · rw [←sparse] at l
      exact (first n).trans (by rw [←sparse]; exact nested_cut Path.belowB p l (e ▸ upper))
    exact TR.force_prefix (position n) (TR.order_path (std _) p l.le) (first n) lo.le
  have sz : (joint n).length < Y.length := Nat.lt_of_not_ge fun k =>
    lo.ne (congrArg R (pre.eq_of_length_le k))
  rw [size_joint] at sz
  exact ⟨Y,⟨p,e,pre,sz⟩,fun Z g => TR.same_rank g.1 p (g.2.1.trans e.symm)⟩

#print axioms small_cases
#print axioms address
#print axioms rises_one
#print axioms join_all
#print axioms join_len
#print axioms join_lub
#print axioms join_pin
end IBLP.Shift.Weak
