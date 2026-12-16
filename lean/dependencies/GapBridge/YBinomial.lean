import GapBridge.YPascalStep
import OneYTruth.PairPTO.ActualOrdinal

/-! A closed arithmetic formula for iterated lifts on the original alphabet. -/
namespace OneY.Pascal
open YCertificate Numeric

def mix (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => v i
  | n+1,i => q * mix q v n i + mix q v n (i+1)

def col (q : ℕ) (v : ℕ → ℕ) (i n : ℕ) := mix q v n i

theorem shift (q : ℕ) (v : ℕ → ℕ) (n r i : ℕ) :
    triangle (col q v i) n (r+1) = q * triangle (col q v i) n r +
      triangle (col q v (i+1)) n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [triangle]
    have a := ih r
    have b := ih (r+1)
    rw [Nat.mul_add]
    omega

theorem add_one (q : ℕ) (v : ℕ → ℕ) (n i : ℕ) :
    triangle (col q v i) n 0 = mix (q+1) v n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [triangle,shift,ih,ih,mix,Nat.succ_mul]
    omega

theorem binom (q : ℕ) (v : ℕ → ℕ) (n i : ℕ) :
    mix q v n i = ∑ j ∈ Finset.range (n+1), n.choose j * q^(n-j) * v (i+j) := by
  induction n generalizing i with
  | zero => simp [mix]
  | succ n ih =>
    let left (j : ℕ) := q * (n.choose j * q^(n-j) * v (i+j))
    let right (j : ℕ) := n.choose j * q^(n-j) * v (i+1+j)
    let total (j : ℕ) := (n+1).choose j * q^(n+1-j) * v (i+j)
    have step : ∀ j, j < n+1 → total (j+1) = right j + left (j+1) := by
      intro j hj
      dsimp only [total,right,left]
      rw [Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,Nat.add_mul,Nat.add_mul,
        show i+1+j=i+(j+1) by omega]
      congr 1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|lt
      · subst j
        simp
      · rw [show n-j = (n-(j+1))+1 by omega,Nat.pow_succ]
        ac_rfl
    have zero : total 0 = left 0 := by
      simp [total,left]
      rw [Nat.pow_succ]
      ac_rfl
    have endz : left (n+1) = 0 := by simp [left]
    have move : (∑ j ∈ Finset.range (n+1), left (j+1)) + left 0 =
        ∑ j ∈ Finset.range (n+1), left j := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ,endz,Nat.add_zero]
    rw [mix,ih,ih,Finset.mul_sum]
    change (∑ j ∈ Finset.range (n+1), left j) + (∑ j ∈ Finset.range (n+1), right j) =
      ∑ j ∈ Finset.range (n+1+1), total j
    rw [Finset.sum_range_succ' total,zero,
      Finset.sum_congr rfl (fun j l => step j (Finset.mem_range.mp l)),
      Finset.sum_add_distrib, Nat.add_assoc, move, Nat.add_comm]

theorem zero_shift (v : ℕ → ℕ) (c r : ℕ) : mix 0 v c r = v (r+c) := by
  induction c generalizing r with
  | zero => rfl
  | succ c ih => rw [mix,Nat.zero_mul,Nat.zero_add,ih,show r+1+c=r+(c+1) by omega]

theorem len_pow (s : ZeroY.Expr) (q : ℕ) :
    (up^[q] s).values.length = s.values.length := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', length,ih]

theorem coord (s : ZeroY.Expr) (q c : ℕ) (l : c < s.values.length) :
    val (up^[q] s) 0 c = mix q (val s 0) c 0 := by
  induction q generalizing c with
  | zero => rw [zero_shift,Nat.zero_add];rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',read (by rw [len_pow];exact l),face,
      if_pos (Nat.zero_le _), Nat.sub_zero, ← add_one]
    apply tri_eq
    intro k h
    exact ih k (by omega)

/-- All n, all columns. Multiplication here is on natural-number entries. -/
theorem formula (s : ZeroY.Expr) (q c : ℕ) (l : c < s.values.length) :
    val (up^[q] s) 0 c = ∑ j ∈ Finset.range (c+1),
      c.choose j * q^(c-j) * val s 0 j := by
  simp only [coord s q c l,binom,Nat.zero_add]

#print axioms formula
end OneY.Pascal
