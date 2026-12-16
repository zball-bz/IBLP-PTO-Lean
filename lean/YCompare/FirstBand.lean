import YCompare.Width
import Weak.Join

/-! Arbitrary widths with only payment row zero, and the first unrestricted widths. -/
namespace YCompare.Meter
open OneY.PairPTO Ordinal
open scoped Ordinal
variable {w : Weight} {m n c u : ℕ} {D E : Scores} {f : ℕ → ℕ}

theorem carry_zero (p : SingleTop 1 n D m E f) (i : Interval D n)
    (s : Safe D n w) :
    Interval E m ∧ ∃ v, Safe E m v ∧ total v m=total w n := by
  induction p with
  | refl => exact ⟨i,w,s,rfl⟩
  | @step l F g c u k r _ cu ul hk pay rule ih =>
    obtain ⟨a,h,q,e⟩ := ih
    obtain rfl : k=0 := by omega
    obtain rfl : r=0 := by omega
    exact ⟨a.copy cu ul pay,_,q.copy a cu ul pay,(cost_copy q a cu ul pay).trans e⟩

theorem budget_zero (p : Acc (SingleTop.R 1) (n,D)) (i : Interval D n) (s : Safe D n w) :
    p.rank ≤ total w n := by
  suffices aux : ∀ x : ℕ × Scores, ∀ p : Acc (SingleTop.R 1) x, ∀ v, Interval x.2 x.1 →
      Safe x.2 x.1 v → p.rank ≤ total v x.1 from aux _ p w i s
  intro x a
  induction a with
  | intro x _ ih =>
    intro v h e
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨⟨k,G⟩,p'⟩
    apply Order.succ_le_iff.mpr
    have q := ih (k,G) p'
    obtain ⟨r,F,g,t,b,u⟩ := p'
    change G=F at u
    subst G
    obtain ⟨a,z,d,w⟩ := carry_zero t h e
    have cut : Interval F k :=
      ⟨a.valid.trim b.le,fun {_ _ _} u v r p => a.full u v (r.trans b) p⟩
    exact (q z cut (d.trim b.le)).trans_lt ((strict z b (d.pos b)).trans_eq w)

noncomputable def zeroPay := SingleTop.rank (s:=1) (by decide)

theorem zero_bound (n : ℕ) : zeroPay n ≤ total (initial n) n :=
  budget_zero (n:=n) (D:=Scores.initial) (SingleTop.acc (s:=1) (by decide) n)
    (initial_intervals _) (initial_safe _ _)

theorem zero_small (n : ℕ) : zeroPay n < epsilonAbove 0 :=
  (zero_bound n).trans_lt (initial_small n)

theorem zero_entry (n : ℕ) : rho (Flat.branch n) ≤ zeroPay (n+2) := by
  have u := Flat.branch_flat n
  have q : Capped.Small 0 (Flat.branch n).val :=
    ⟨u.shallow,fun _ _ _ l => (Nat.not_lt_zero _ l).elim,u.cap⟩
  have l := Capped.rank_le _ q
  rw [Flat.branch_len] at l
  exact l

open IBLP IBLP.WF030 IBLP.Shift
open IBLP.Shift.Bands (X)
open Flat (pair origin branch)

theorem physical_child (n : ℕ) :
    rho (branch n) = IBLP.Shift.R (op pair (n+2)) ∧
    IBLP.Shift.R (op pair (n+2)) = Tower (n+2) := by
  have q (i : ℕ) : IBLP.Shift.R (origin.rep (i+1)) = Tower (i+1) := by
    induction i with
    | zero =>
      change IBLP.Shift.R Flat.low = ω^(0:Ordinal.{0})
      rw [Flat.low_rank,opow_zero]
    | succ i ih =>
      have l := origin.rep_lift rfl (sound030.ofPath Flat.pair_path) (clean Flat.low_path) i
      change IBLP.Shift.R (origin.rep (i+2)) = _
      rw [l,ih,show origin.first=Flat.low by rfl,Flat.low_rank,one_mul];rfl
  refine ⟨Flat.child_eq n,?_⟩
  rw [←(Flat.align n).2,Flat.draw_branch,←Flat.chain]
  exact q (n+1)

theorem uniform (n : ℕ) :
    IBLP.Shift.R (op pair (n+2)) ≤ zeroPay (n+2) ∧
    zeroPay (n+2) < IBLP.Shift.R (op pair (2*(n+2)+2)) := by
  refine ⟨(physical_child n).1.symm.trans_le (zero_entry n),?_⟩
  rw [(physical_child _).2]
  apply (zero_bound _).trans_lt
  apply add_closed (isPrincipal_add_omega0_opow (Tower (2*(n+2)+1))) (opow_pos _ omega0_pos)
  intro i _
  change Tower (2*(n+2-i)) < Tower (2*(n+2)+1+1)
  exact tower_mono (by omega)

theorem zero_exact :
    (⨆ n, zeroPay n) = IBLP.Shift.R pair ∧
    (⨆ n, zeroPay n) = roundRank (s:=1) (by decide) 3 := by
  have h : (⨆ n, zeroPay n) = IBLP.Shift.R pair := by
    apply le_antisymm
    · exact ciSup_le fun n => (zero_small n).le.trans_eq Flat.epsilon_zero.2.symm
    rw [expand_lim (sound030.ofPath Flat.pair_path) (by decide)]
    exact ciSup_le fun n => (uniform n).1.trans (le_ciSup Ordinal.bddAbove_of_small (n+2))
  exact ⟨h,h.trans aligned.2.symm⟩

theorem within_one (m : ℕ) (l : m ≤ 3) :
    roundRank (s:=1) (by decide) m < IBLP.Shift.R (X 0) := by
  have a : pair <+: X 0 := ⟨[⟨2,[0,1,2,3],[]⟩,⟨1,[2,3,4],[]⟩],rfl⟩
  exact ((roundRank_strict (s:=1) (by decide)).monotone l).trans_lt
    (aligned.2.trans_lt (proper_lt (sound030.ofPath (Bands.std 0)) a (by decide)))

theorem within_two (k : ℕ) (h : 0<k)
    (p : seedRank (k+1) ≤ IBLP.Shift.R (X (k-1))) (m : ℕ) (l : m ≤ 2) :
    roundRank (s:=k+1) (by omega) m < IBLP.Shift.R (X k) := by
  have a := Weak.rises_one (k-1)
  rw [Nat.sub_add_cancel h] at a
  exact ((roundRank_strict (s:=k+1) (by omega)).monotone l).trans_lt
    ((Two.exact_two h).1.trans_lt (p.trans_lt (a.1.trans a.2)))

#print axioms budget_zero
#print axioms uniform
#print axioms zero_exact
#print axioms within_one
#print axioms within_two
end YCompare.Meter
