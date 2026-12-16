import TR.CrossRoad

/-! Exact A-stair expansions for indices 0 and 3 in the six adjacent
positions. For 0301, a five-row base replaces the positive-level seed. -/
namespace IBLP.Shift.TR.Cross
open WF030

def fork (n a : ℕ) := layers n ++ [start a ((layers n).length+1)]
def runFork (n a t : ℕ) := crossed (tail n) (a-3) (layers n) a t

theorem cases_of_road {n a : ℕ} {P : List ℕ} (g : Road (layers n) 3 P a) (m : ℕ) :
    op (fork n a) (m+2)=runFork n a (m+1) ∧
    2*(op (fork n a) (m+2)).length =
      2*(layers n).length + 2*(m+1)*((tail n).length+1) + (m+1)*(m+2)*(P.length+2) := by
  have v := g.ends
  have t : (layers n).length=3+(tail n).length := by rw [split,List.length_append];rfl
  have p : 0<a-3 := by omega
  have h := crossing n (a-3) m p (by omega)
  rw [Nat.add_sub_of_le v.1.le] at h
  have u := g
  rw [split] at u
  have nt : Road (base++tail n) 3 P (3+(a-3)) := by rw [Nat.add_sub_of_le v.1.le];exact u
  have r := count (valid n) nt (road_low (layers_prior n) g) (m+1)
  rw [List.length_cons,List.length_cons,show P.length+1+1=P.length+2 by omega] at r
  unfold fork runFork
  rw [h]
  constructor
  · rfl
  rw [Nat.mul_succ (m+1) (m+1)]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at r ⊢
  omega

theorem z3_law (n m : ℕ) :
    op (Z n 3) (m+2) = runFork (n+1) (slot n) (m+1) ∧
    2*(op (Z n 3) (m+2)).length =
      2*(seed n).length + 2*(m+1)*((tail (n+1)).length+1) + (m+1)*(m+2)*(n+3) := by
  have q := (layers_road n).lift (show layers n <+: layers (n+1) by
     rw [layers_next];exact List.prefix_append _ _)
  have c := cases_of_road q m
  rw [trail_len] at c
  rw [Z3,seed_eq]
  exact c

theorem z0_law (n m : ℕ) :
    op (Z n 0) (m+2) = runFork (n+1) (slot (n+1)) (m+1) ∧
    2*(op (Z n 0) (m+2)).length =
      2*(seed n).length + 2*(m+1)*((tail (n+1)).length+1) + (m+1)*(m+2)*(n+4) := by
  have c := cases_of_road (layers_road (n+1)) m
  rw [trail_len] at c
  rw [Z0,seed_eq]
  exact c

theorem numerical_gap (n m : ℕ) :
    2*(op (Z n 0) (m+2)).length =
       2*(op (Z n 3) (m+2)).length+(m+1)*(m+2) := by
  rw [(z0_law n m).2,(z3_law n m).2,Nat.mul_succ ((m+1)*(m+2)) (n+3)]
  omega

theorem D1 : op IBLP.D 1 = fork 0 5 := by cbv

theorem kp_law (m : ℕ) :
    op (op IBLP.D 1) (m+2) = runFork 0 5 (m+1) ∧
    2*(op (op IBLP.D 1) (m+2)).length = 10+2*(m+1)*3+(m+1)*(m+2)*3 := by
  rw [D1]
  exact cases_of_road (layers_road 0) m

#print axioms z3_law
#print axioms z0_law
#print axioms numerical_gap
#print axioms kp_law
end IBLP.Shift.TR.Cross
