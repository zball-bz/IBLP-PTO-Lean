import Carry.PowerRank

/-! Numerical values of all rows in a power word. Taking one
extraction decreases the base by one. -/
namespace OneY.PairPTO.Native.Mixed
open Numeric
variable {s L i x j b : ℕ}

theorem reconstruct (l : i<s)
    (next : ∀ x, x≤L → (layers (word (power s L)) (i+1)).row.value x=b^x)
    (hx : x≤L) (hj : j≤x) :
    (rows (layers (word (power s L)) i).row j).value x=b^j*(b+1)^(x-j) := by
  let a := (layers (word (power s L)) i).row
  have top (q) (h : q≤L) : (rows a q).value q=b^q := by
    have t : topValue a q=b^q := next q h
    rw [topValue,show height a q=q from power_height l h] at t
    exact t
  induction x generalizing j with
  | zero =>
    rw [show j=0 by omega]
    simpa using top 0 hx
  | succ x ih =>
    suffices all : ∀ d j, j+d=x+1 → (rows a j).value (x+1)=b^j*(b+1)^d from
      all (x+1-j) _ (by omega)
    intro d
    induction d with
    | zero =>
      intro q e
      rw [show q=x+1 by omega]
      simpa using top (x+1) hx
    | succ d inner =>
      intro q e
      have step : (rows a q).difference (x+1)=b^(q+1)*(b+1)^d :=
        inner (q+1) (by omega)
      have p : (rows a q).forest.parent (x+1)=some x :=
        power_parent l hx (by omega : q≤x)
      have lt := (rows a q).parent_values p
      have w : (rows a q).value x=b^q*(b+1)^d := by
        rw [show d=x-q by omega]
        exact ih (j:=q) (by omega) (by omega)
      simp only [Row.difference,p] at step
      rw [pow_succ] at step
      rw [pow_succ (b+1),Nat.mul_add,Nat.mul_one,Nat.mul_add,← Nat.mul_assoc,
        Nat.mul_right_comm (b^q) _ b]
      omega

theorem digit (h : i+b=s) (l : x≤L) :
    (layers (word (power s L)) i).row.value x=(b+1)^x := by
  induction b generalizing i x with
  | zero =>
    rw [show i=s by omega,flat l];simp
  | succ b ih =>
    have next : ∀ x, x≤L → (layers (word (power s L)) (i+1)).row.value x=(b+1)^x :=
      fun _ l => ih (by omega) l
    have q := reconstruct (by omega : i<s) next l (Nat.zero_le _)
    simp only [pow_zero,Nat.one_mul,Nat.sub_zero] at q
    exact q

theorem values (s L : ℕ) :
    (power s L).values=(List.range (L+1)).map fun x => (s+1)^x := by
  apply List.ext_getElem
  · simp [power_length]
  intro i a b
  have l := a
  rw [power_length] at l
  have eq : (power s L).values[i]?.getD 1=(s+1)^i :=
    digit (show 0+s=s by omega) (by omega : i≤L)
  rw [List.getElem?_eq_getElem a] at eq
  rw [List.getElem_map,List.getElem_range]
  exact eq

#print axioms values
end OneY.PairPTO.Native.Mixed
