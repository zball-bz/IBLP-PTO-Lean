import YNext.WarpFace

/-! A row of bands at arbitrary finite depth. Local positions 0 and 1
are the previous terminal pair and the previous guard. The first two
physical points play those roles at level zero. -/
namespace YNext.Tower
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}


def base (S : Sizes) : ℕ→ℕ
  | 0 => 0
  | i+1 => base S i+B (S i)

def pt (S : Sizes) (l i : ℕ) := base S l+i
def tip (S : Sizes) (d : ℕ) := pt S d 1
def blue (S : Sizes) (l : ℕ) := pt S l 2
def alpha (S : Sizes) (l t : ℕ) := pt S l (A t)
def beta (S : Sizes) (l t : ℕ) := pt S l (B (t+1))
def guard (S : Sizes) (l : ℕ) := tip S (l+1)

@[simp] theorem base0 (S : Sizes) : base S 0=0 := rfl
theorem successor (S : Sizes) (l : ℕ) : base S (l+1)=base S l+B (S l) := rfl
theorem tip_eq (S : Sizes) (l : ℕ) : tip S l=base S l+1 := rfl
theorem guard_eq (S : Sizes) (l : ℕ) : guard S l=pt S l (B (S l)+1) := by
  rw [guard,tip_eq,successor,pt,Nat.add_assoc]
theorem second (S : Sizes) : tip S 0=1 := rfl
theorem blue_eq (S : Sizes) (l : ℕ) : blue S l=tip S l+1 := rfl
theorem beta_eq (S : Sizes) (l t : ℕ) : beta S l t=alpha S l t+1 := by
  rw [beta,alpha,B_step,pt,pt,Nat.add_assoc]

theorem base_rise (h : i<j) : base S i<base S j := by
  induction h with
  | refl => rw [successor];have := B_pos (S i);omega
  | step u ih => rw [successor];omega

theorem base_mon (h : i≤j) : base S i≤base S j :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun q => (base_rise q).le)
theorem tip_mon (h : i≤j) : tip S i≤tip S j := Nat.succ_le_succ (base_mon h)
theorem tip_rise (h : i<j) : tip S i<tip S j := Nat.succ_lt_succ (base_rise h)
theorem pt_mon (h : i≤j) : pt S l i ≤ pt S l j := Nat.add_le_add_left h _
theorem pt_rise (h : i<j) : pt S l i < pt S l j := Nat.add_lt_add_left h _

theorem beta_bound (l : t<S i) : beta S i t+1≤guard S i := by
  rw [beta,guard_eq,pt,pt]
  have := B_le (show t+1≤S i from l)
  omega

theorem alpha_pos (S : Sizes) (i j : ℕ) : 0<alpha S i j := by unfold alpha pt A;omega
theorem beta_pos (S : Sizes) (i j : ℕ) : 0<beta S i j := by rw [beta_eq];omega
theorem blue_pos (S : Sizes) (i : ℕ) : 0<blue S i := Nat.succ_pos _
theorem tip_pos (S : Sizes) (i : ℕ) : 0<tip S i := Nat.succ_pos _

theorem layer (s : 1≤t) (u : t<tip S n) :
    ∃ k i, k<n ∧ 1≤ i ∧ i≤B (S k) ∧ t=pt S k i := by
  induction n with
  | zero => rw [second] at u;omega
  | succ n ih =>
    rcases lt_or_ge t (tip S n) with h|h
    · obtain ⟨k,i,l,v,e,r⟩ := ih h
      exact ⟨k,i,by omega,v,e,r⟩
    rw [tip_eq] at h
    rw [tip_eq,successor] at u
    exact ⟨n,t-base S n,by omega,by omega,by omega,by rw [pt];omega⟩

theorem position (s : 1<t) (u : t≤tip S n) :
    ∃ k i, k<n ∧ 2≤ i ∧ i≤B (S k)+1 ∧ t=pt S k i := by
  obtain ⟨k,i,h,v,g,e⟩ := layer (S:=S) (n:=n) (by omega : 1≤t-1) (by omega)
  exact ⟨k,i+1,h,by omega,by omega,by unfold pt at *;omega⟩

def Agree (S T : Sizes) (n : ℕ) := ∀ i, i<n → S i=T i

namespace Agree
variable (a : Agree S T n)
include a
theorem base_eq (l : i≤n) : base S i=base T i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [successor,successor,ih (by omega),a i l]
theorem pt_eq (l : i≤n) (j : ℕ) : pt S i j=pt T i j := by rw [pt,pt,a.base_eq l]
theorem tip_eq (l : i≤n) : tip S i=tip T i := a.pt_eq l _
theorem trim (l : i≤n) : Agree S T i := fun _ h => a _ (h.trans_le l)
theorem symm : Agree T S n := fun _ h => (a _ h).symm
end Agree

end YNext.Tower
