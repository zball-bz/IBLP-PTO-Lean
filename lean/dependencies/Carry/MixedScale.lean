import Carry.Bridge
import OneY.PairPTO.Geometric

/-! Only lower bands need physical followers and a scaled row number.
On the final band we may pay the literal price, including zero. -/
namespace OneY.PairPTO.Native.Mixed
open Window.Relax
variable {B r n m c u k i x y j d : ℕ} {D E F : Scores} {f g : ℕ → ℕ}

def Upper (r n : ℕ) (D E : Scores) (f : ℕ → ℕ) :=
  ∀ ⦃x y⦄, x≤y → y<n → D r x y ≤ E r (f x) (f y)

theorem Upper.trim (a : Upper r n D E f) (l : m≤n)
    (eq : ∀ ⦃x y⦄, x≤y → y<m → F r (f x) (f y)=E r (f x) (f y)) :
    Upper r m D F f := by
  intro x y xy ym
  rw [eq xy ym]
  exact a xy (ym.trans_le l)

def price (B r k j : ℕ) := if k=r then j else B+2*j

theorem payable (a : Scale.Models B r n D E f) (b : Upper r n D E f)
    (cu : c<u) (un : u<n) (hk : k<r+1) (q : j+1≤D k c u) :
    price B r k j < E k (f c) (f u) := by
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|e
  · subst k;rw [price,if_pos rfl];exact q.trans (b cu.le un)
  rw [price,if_neg e.ne];exact a.pay e cu un q

theorem lower (t : Scale.Transition (r+1) n c u k (price B r k j) E F f g) :
    Scale.Transition r n c u k (B+2*j) E F f g := by
  refine ⟨t.increasing,fun l => t.input (Nat.lt_succ_of_lt l),
    fun l => t.old (Nat.lt_succ_of_lt l),?_⟩
  intro i x y hi a b q l
  rw [t.cross (Nat.lt_succ_of_lt hi) a b q l]
  by_cases e : k=r
  · subst k;simp [Score.seam,Score.cap,hi]
  simp [price,e]

theorem upper (a : Upper r n D E f) (cu : c<u) (un : u<n) (hk : k<r+1)
    (t : Scale.Transition (r+1) n c u k (price B r k j) E F f g) :
    Upper r (n+(u-c)) (Scores.copy D c u k j) F g := by
  have le := Nat.le_of_lt_succ hk
  have hl := Nat.lt_succ_self r
  intro x y xy yn
  unfold Scores.copy
  rcases Neighbour.rect xy cu un yn with l|⟨p,q,rfl,rfl,pq,qn⟩|⟨q,rfl,cx,xu,cq,qn⟩
  · rw [t.input hl xy l,Score.copy_internal l]
    exact a xy (l.trans un)
  · rw [t.old hl pq qn,Score.copy_old cu pq,Score.updated_above le,Score.updated_above le]
    exact a pq qn
  rw [t.cross hl cx xu cq qn,Score.copy_cross cu cx xu cq,Score.seam,Score.seam,
    Score.updated_above le,Score.updated_above le]
  exact min_le_min (min_le_min (by
    unfold Score.cap price
    split_ifs <;> omega) (a xu.le un)) (a cq qn)

#print axioms upper
end OneY.PairPTO.Native.Mixed
