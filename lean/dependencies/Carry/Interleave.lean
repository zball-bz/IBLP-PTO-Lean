import Carry.Crown

/-!
For every r>0 the window with H public roots is strictly between the
free ranks at widths H+1 and H+2. In particular the threshold in the
width parameter is exact. At r=0 we give a separate bound.
-/
namespace OneY.PairPTO.Window.Relax.Narrow
open Ordinal
variable {r H J c n : ℕ} {D : Scores}

theorem endBound {a : Ordinal.{0}} (h : typein lt (right r H) ≤ a) :
    orderType r H ≤ Order.succ a := by
  apply le_of_forall_lt
  intro o p
  obtain ⟨y,rfl⟩ := typein_surj (@lt r H) p
  apply Order.lt_succ_iff.mpr
  rcases top y with e|e
  · rw [e];exact h
  exact ((typein_lt_typein lt).mpr e).le.trans h

theorem shorter (u : n<c) (a : Acc (step r) (c,D)) :
    ∃ b : Acc (step r) (n,D), b.rank<a.rank := by
  have e : step r (n,D) (c,D) := ⟨_,_,_,.refl,u,rfl⟩
  exact ⟨a.inv e,a.rank_lt_of_rel e⟩

theorem headroom (r H J : ℕ) (hj : H≤J) :
    ∃ D, Crown r J (J+4) D ∧
      ∃ a : Acc (step r) (H+4,D), Order.succ a.rank<cost r (J+2) := by
  obtain ⟨D,e,p,s⟩ := stack r J 4
  have R : step r (H+5,D) (start (J+2)) := ⟨_,_,_,p,by dsimp;omega,rfl⟩
  let b : Acc (step r) (H+5,D) := (acc r (J+2)).inv R
  obtain ⟨a,low⟩ := shorter (Nat.lt_succ_self (H+4)) b
  exact ⟨D,s,a,(Order.succ_le_iff.mpr low).trans_lt ((acc r (J+2)).rank_lt_of_rel R)⟩

theorem sharp (r H : ℕ) (hr : 0<r) : orderType r H < cost r (H+2) := by
  obtain ⟨D,v,a,q⟩ := headroom r H H le_rfl
  exact (endBound (marked _ hr (v.record (by omega) hr) a)).trans_lt q

theorem single (H : ℕ) : orderType 0 H < cost 0 (H+3) := by
  obtain ⟨D,v,a,q⟩ := headroom 0 H (H+1) (by omega)
  exact (endBound (Relax.marked _ (v.static (by omega)) a)).trans_lt q

theorem interleave (r H : ℕ) (hr : 0<r) (hh : 0<H) :
    cost r (H+1)<orderType r H ∧ orderType r H<cost r (H+2) :=
  ⟨small _ _ _ le_rfl hh,sharp _ _ hr⟩

theorem exactly (hr : 0<r) (hh : 0<H) :
    orderType r H ≤ cost r n ↔ H+2≤n := by
  constructor
  · intro e
    by_contra! b
    exact (small r H n (by omega) hh).not_ge e
  exact fun e => (sharp r H hr).le.trans ((inc r).monotone e)

theorem split (hr : 0<r) (hh : 0<H) :
    cost r n ≤ orderType r H ↔ n≤H+1 := by
  constructor
  · intro h
    by_contra! a
    exact (sharp r H hr).not_ge (((inc r).monotone (by omega : H+2≤n)).trans h)
  exact fun l => (small r H n l hh).le

#print axioms sharp
#print axioms single
#print axioms exactly
#print axioms split
end OneY.PairPTO.Window.Relax.Narrow
