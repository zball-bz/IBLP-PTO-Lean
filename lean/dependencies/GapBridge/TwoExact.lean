import GapBridge.TwoPaid
import GapBridge.YThree

/-! A calibration at fixed width. In particular the rank for width two
uses the full initial segment, and width three sees more than the
proposed gap cut even with only one top row. -/
namespace OneY.PairPTO.Two
open Ordinal Numeric Capped Pascal
variable {s n : ℕ} {D E : Scores}

theorem quiet_rank (a : Acc (R (s+1)) (n,D)) (b : Acc (R s) (n,E))
    (z : Zero s n D) (q : PrefixEq s n D E) : a.rank ≤ b.rank := by
  suffices v : ∀ x : ℕ × Scores, ∀ a : Acc (R (s+1)) x, ∀ E : Scores,
      ∀ b : Acc (R s) (x.1,E), Zero s x.1 x.2 → PrefixEq s x.1 x.2 E → a.rank ≤ b.rank from
    v _ a E b z q
  intro x h
  induction h with
  | intro x _ ih =>
    intro G g l r
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,p⟩
    obtain ⟨H,t,v,w⟩ := project l r p
    have u : R s (y.1,H) (x.1,G) := t
    exact Order.succ_le_iff.mpr ((ih y p H (g.inv u) v w).trans_lt (g.rank_lt_of_rel u))

theorem two_upper (h : 0 < s) :
    roundRank (s:=s+1) (Nat.zero_lt_succ _) 2 ≤ seedRank (s+1) := by
  unfold roundRank
  rw [Acc.rank_eq,Ordinal.iSup_le_iff]
  rintro ⟨⟨w,F⟩,q⟩
  obtain ⟨N,E,t,z,b⟩ := first q
  have p : R s (w,E) (start N) := t
  have a := round_accessible h N
  have small : (a.inv p).rank < seedRank (s+1) :=
    (a.rank_lt_of_rel p).trans (roundRank_lt h _)
  apply Order.succ_le_iff.mpr
  exact (quiet_rank _ (a.inv p) z b).trans_lt small

theorem seed_small (s : ℕ) : Small s (.seed (s+1)) := by
  induction s with
  | zero =>
    constructor
    · intro i y hi hy
      change y < 2 at hy
      have top : (layers (Native.word (.seed 1)) 1).row.value y = 1 := by
        rcases (by omega : y=0 ∨ y=1) with rfl|rfl <;> rfl
      have low := (layers_value_antitone (Native.word (.seed 1)) hi y).trans_eq top
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        ((height_lt _ ((layers (Native.word (.seed 1)) i).positive y)).trans_le low))
    · intros;omega
    · intro y hy
      change y < 2 at hy
      rcases (by omega : y=0 ∨ y=1) with rfl|rfl <;> decide +kernel
  | succ s ih => simpa only [up_seed] using lift_small ih

theorem two_lower (s : ℕ) :
    seedRank (s+1) ≤ SingleTop.rank (s:=s+1) (Nat.zero_lt_succ _) 2 :=
  Capped.rank_le (seedWord (s+1)) (seed_small s)

/-- Both width-two ranks are exactly the preceding seed. -/
theorem exact_two (h : 0 < s) :
    roundRank (s:=s+1) (Nat.zero_lt_succ _) 2 = seedRank (s+1) ∧
    SingleTop.rank (s:=s+1) (Nat.zero_lt_succ _) 2 = seedRank (s+1) := by
  have u := two_upper h
  have l := two_lower s
  have m := SingleTop.within (Nat.zero_lt_succ s) 2
  exact ⟨le_antisymm u (l.trans m),le_antisymm (m.trans u) l⟩

/-- In this statement q=n-1. No conjecture about Gap semantics is used. -/
theorem strip (q : ℕ) :
    roundRank (s:=q+2) (by omega) 2 < rho (proposal q) ∧
    rho (proposal q) < SingleTop.rank (s:=q+2) (by omega) 3 := by
  refine ⟨?_,Capped.upper q⟩
  rw [(exact_two (Nat.zero_lt_succ q)).1]
  rw [show q+1+1=2+q by omega]
  exact (window q).1.trans (window q).2.1

#print axioms exact_two
#print axioms strip
end OneY.PairPTO.Two
