import YNext.TreeRestore

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

open Row (bump)

/-! The two first addresses, 1 and 2. Every physical column used
for the ledger has both. Consequently a horizontal insertion never
changes an edge at either fixed address. -/
def Two (F : Frame) := ∀ ⦃x⦄, x<F.width → In F x 2

theorem two_eq : (2:Row)=bump 1 0 := by
  apply Row.ext
  intro i
  cases i with
  | zero => rw [Row.coeff_bump_at];rfl
  | succ i =>
    rw [Row.coeff_bump_high (Nat.zero_lt_succ _)]
    change Row.coeff (Row.ofList [2]) _=Row.coeff (Row.ofList [1]) _
    rw [Row.coeff_ofList_above _ _ (by simp),Row.coeff_ofList_above _ _ (by simp)]
theorem one_two : (1:Row)<2 := two_eq.symm ▸ Row.lt_bump 1 0

theorem two_le_of_one_lt (p : (1:Row)<s) : (2:Row)≤s :=
  two_eq.trans_le ((Row.bump_mono_exponent 1 (Nat.zero_le _)).trans (Row.bump_last_le p))

theorem Push.large (e : Push F K c a l) (t : Two F) : (2:Row)≤a := by
  have y := e.base.positive e.source e.room.leaf
  rcases y.lt_or_eq with y|y
  · exact two_le_of_one_lt y
  subst a
  have v := e.room.stop (t e.source) one_two
  exact ((Row.bump_strictMono_exponent 1 (Nat.zero_lt_succ l)).not_ge (v.trans_eq two_eq)).elim

theorem Push.second (e : Push F K c a l) (t : Two F) : Two (extend F c a l) :=
  fun _ h => small_leaf (t h) (e.large t)

theorem Push.preserve (e : Push F K c a l) (t : Two F) (q : s≤2)
    (g : F.arrow s x y) : (extend F c a l).arrow s x y := by
  rcases (q.trans (e.large t)).lt_or_eq with h|h
  · exact arrow.mpr (.inl ⟨_,g,before h⟩)
  subst s;exact held g

namespace Edits
variable (e : Edits K n F G)
include e

theorem second (t : Two F) : Two G := by
  induction e with
  | refl => exact t
  | step _ d => exact d.second t
  | thenDo _ _ x y => exact y (x t)

theorem preserve (t : Two F) (q : s≤2) (g : F.arrow s x y) : G.arrow s x y := by
  induction e with
  | refl => exact g
  | step _ d => exact d.preserve t q g
  | thenDo p _ a b => exact b (p.second t) (a t g)

end Edits

#print axioms Edits.preserve
end
end YNext.TreeBook
