import Carry.Forecast

/-!
The diagonal obstruction. Using any *fixed* meter below the same
two-letter limit does not change the supremum over initial widths.
For fixed width, varying the meter instead gives the smaller of the
unrestricted rank and this limit.
-/
namespace OneY.PairPTO.Window.Relax.Meter
open Ordinal
open scoped Ordinal
variable {I : Type} {L : I → I → Prop} {x y : I}
  {r n m H k : ℕ} {D E : Scores} {a b z : ℕ × Scores} {f : ℕ → ℕ}
  {α β : Ordinal.{0}}

theorem add_lt (d : α<seedRank (r+2)) (e : β<seedRank (r+2)) :
    α+β<seedRank (r+2) := by
  have p := isPrincipal_add_omega0_opow (seedRank (r+2))
  rw [seed_fixed (Nat.zero_lt_succ r)] at p
  exact p d e

theorem prod_lt (d : α<seedRank (r+2)) (e : β<seedRank (r+2)) :
    α*β<seedRank (r+2) := by
  have p := (isNormal_opow one_lt_omega0).strictMono
  calc
    _ ≤ ω^α * ω^β := (mul_le_mul_left (show α≤ω^α from p.le_apply) _).trans
      (mul_le_mul_right (show β≤ω^β from p.le_apply) _)
    _ = ω^(α+β) := (opow_add ..).symm
    _ < ω^(seedRank (r+2)) := p (add_lt d e)
    _ = _ := seed_fixed (Nat.zero_lt_succ _)

theorem below (r n : ℕ) (h : Acc L x) (e : h.rank<seedRank (r+2)) :
    rank L r n x < seedRank (r+2) := by
  have z : fixed r (n+2)<seedRank (r+2) := by
    rw [finite];exact roundRank_lt _ _
  exact ((grows L x r).monotone (by omega : n≤n+2)).trans_lt
    ((bound r n h).trans_lt (add_lt (prod_lt z e) z))

theorem limit (r : ℕ) (h : Acc L x) (e : h.rank<seedRank (r+2)) :
    (⨆ n, rank L r n x) = seedRank (r+2) := by
  refine le_antisymm (ciSup_le fun n => (below _ n h e).le) ?_
  rw [←guarded r]
  apply ciSup_le
  intro n
  have t : fixed r n ≤ rank L r n x :=
    lower_bound (access (L:=L) (acc r n) x) (accTest (acc _ _))
  exact t.trans (le_ciSup bddAbove_of_small _)

theorem debit (h : Acc L x) (e : α<h.rank) :
    ∃ y, ∃ p : L y x, α ≤ (h.inv p).rank := by
  by_contra! b
  apply e.not_ge
  rw [Acc.rank_eq h,Ordinal.iSup_le_iff]
  rintro ⟨y,p⟩
  exact Order.succ_le_iff.mpr (b y p)

theorem bill (L : I → I → Prop) (s : Prep r n D m E f) :
    ∃ k : ℕ, ∀ x, ∀ (h : Acc L x) (α : Ordinal.{0}), α+k≤h.rank →
    ∃ y, ∃ z : Acc L y, Script L r x n D y m E ∧ α≤z.rank := by
  induction s with
  | refl =>
    refine ⟨0,?_⟩
    intro x a α e
    exact ⟨_,a,.refl,by simpa using e⟩
  | step _ cu un hi pay ih =>
    obtain ⟨k,w⟩ := ih
    refine ⟨k+1,?_⟩
    intro x h α e
    have p : α+1+(k : Ordinal) ≤ h.rank := by
      rw [add_assoc,←Nat.cast_one (R:=Ordinal),←Nat.cast_add,Nat.add_comm 1];exact e
    obtain ⟨y,a,z,g⟩ := w x h (α+1) p
    obtain ⟨j,t,k⟩ := debit a ((lt_add_of_pos_right α zero_lt_one).trans_le g)
    exact ⟨_,_,.more z cu un (Nat.le_of_lt_succ hi) pay (.inl t),k⟩

theorem funds (p : step r b a) (h : Acc L x) (e : α+ω≤h.rank) :
    ∃ y, ∃ t : Acc L y, move L r (y,b) (x,a) ∧ α≤t.rank := by
  obtain ⟨m,E,f,w,d,z⟩ := p
  obtain ⟨k,v⟩ := bill L w
  obtain ⟨y,t,p,a⟩ := v x h α ((add_le_add_right (natCast_lt_omega0 k).le _).trans e)
  subst E
  exact ⟨_,t,⟨_,p,d⟩,a⟩

theorem horizon (p : Acc (step r) a) (h : Acc L x)
    (t : Acc (move L r) (x,a)) (b : α≤p.rank) (e : ω*α≤h.rank) :
    α≤t.rank := by
  induction p generalizing α x with
  | intro a s ih =>
    apply le_of_forall_lt
    intro γ u
    have z := u.trans_le b
    obtain ⟨v,f,j⟩ := debit (Acc.intro a s) z
    have l : ω*γ+ω≤h.rank := by
      rw [←Ordinal.mul_succ]
      exact (mul_le_mul_right (Order.succ_le_iff.mpr u) _).trans e
    obtain ⟨y,r,p,m⟩ := funds f h l
    exact (ih v f r (t.inv p) j m).trans_lt (t.rank_lt_of_rel p)

theorem bounded {a : State I} (h : Acc (move L r) a) (p : Acc (step r) a.2) :
    h.rank≤p.rank := by
  induction h with
  | intro y h ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨v,q⟩
    exact Order.succ_le_iff.mpr ((ih v q (p.inv (proj q))).trans_lt
      (p.rank_lt_of_rel (proj q)))

noncomputable def entry (r n m : ℕ) : Ordinal.{0} := rank (test r) r n (start m)

theorem columns (r m : ℕ) : (⨆ n, entry r n m)=seedRank (r+2) := by
  have e : fixed r m < seedRank (r+2) := by rw [finite];exact roundRank_lt _ _
  exact limit r (accTest (acc r m)) e

theorem fuel (r : ℕ) (e : α<seedRank (r+2)) : ∃ m, ω * α ≤ fixed r m := by
  have w : (ω : Ordinal.{0}) < seedRank (r+2) := by
    have l : 1<seedRank (r+2) := by
      have v : roundRank (Nat.zero_lt_succ r) 0 < roundRank (Nat.zero_lt_succ r) 1 :=
        roundRank_strict _ (by decide)
      have z := ((Order.succ_le_iff.mpr ((show (0 : Ordinal.{0}) ≤ _ from bot_le).trans_lt v))).trans_lt
        (roundRank_lt _ _)
      simpa using z
    conv => lhs; rw [←opow_one (ω : Ordinal.{0})]
    exact ((isNormal_opow one_lt_omega0).strictMono l).trans_eq
      (seed_fixed (Nat.zero_lt_succ r))
  have t := prod_lt w e
  rw [←guarded r] at t
  obtain ⟨m,p⟩ := Ordinal.lt_iSup_iff.mp t
  exact ⟨m,p.le⟩

theorem rows (r n : ℕ) : (⨆ m, entry r n m)=min (cost r n) (seedRank (r+2)) := by
  apply le_antisymm
  · apply ciSup_le
    intro m
    refine le_min (bounded (access (L:=test r) (acc r n) (start m)) (acc r n)) ?_
    exact (le_ciSup (f:=fun k => entry r k m) bddAbove_of_small n).trans_eq (columns r m)
  apply le_of_forall_lt
  intro α h
  obtain ⟨a,e⟩ := lt_min_iff.mp h
  have es : Order.succ α < seedRank (r+2) := by
    rw [←guarded r] at e ⊢
    obtain ⟨k,u⟩ := Ordinal.lt_iSup_iff.mp e
    exact (Order.succ_le_iff.mpr u).trans_lt (by rw [guarded,finite];exact roundRank_lt _ _)
  obtain ⟨m',w'⟩ := fuel r es
  have k : Order.succ α ≤ entry r n m' := horizon (acc r n) (accTest (acc r m'))
    (access (L:=test r) (acc r n) (start m')) (Order.succ_le_iff.mpr a) w'
  exact (Order.succ_le_iff.mp k).trans_le (le_ciSup bddAbove_of_small m')

#print axioms bound
#print axioms limit
#print axioms horizon
#print axioms columns
#print axioms rows
end OneY.PairPTO.Window.Relax.Meter
