import YNext.TreeState
import OmegaY.Rows.Lift

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

/-! Right translation inside one Cantor block. The amount of
translation is a single jump of degree l. Rows outside that block
are literally unchanged. -/
open Row (bump)

def skip (a : Row) (l : ℕ) (s : Row) :=
  if a≤s then Row.lift a (bump a l) s else s

theorem skip_low (h : s<a) : skip a l s=s := if_neg h.not_ge
theorem skip_high (h : a≤s) : skip a l s=Row.lift a (bump a l) s := if_pos h

@[simp] theorem skip_at (a : Row) (l : ℕ) : skip a l a=bump a l := by
  rw [skip_high le_rfl,Row.lift_at_root]

theorem skip_strict (a : Row) (l : ℕ) : StrictMono (skip a l) := by
  intro s t e
  rcases lt_or_ge s a with x|x
  · rw [skip_low x]
    rcases lt_or_ge t a with h|h
    · rw [skip_low h];exact e
    rw [skip_high h]
    exact (x.trans (Row.lt_bump _ _)).trans_le (Row.lift_ge_target ..)
  rw [skip_high x,skip_high (x.trans e.le)]
  exact Row.lift_strictMono x e

theorem skip_incr (a : Row) (l : ℕ) (s : Row) : s≤skip a l s := by
  rcases lt_or_ge s a with h|h
  · exact (skip_low h).ge
  rw [skip_high h];exact Row.lift_ge_source (Row.lt_bump _ _).le h

theorem skip_upper (h : a≤s) : bump a l≤skip a l s :=
  (skip_at a l).symm.trans_le ((skip_strict a l).monotone h)

theorem skip_ne (a : Row) (l : ℕ) (s : Row) : skip a l s≠a := by
  rcases lt_or_ge s a with h|h
  · rw [skip_low h];exact h.ne
  exact ((Row.lt_bump _ _).trans_le (skip_upper h)).ne'

theorem skip_reset (h : bump a (l+1)≤s) : skip a l s=s := by
  rw [skip_high ((Row.lt_bump a (l+1)).le.trans h)]
  exact Row.lift_eq_of_ge_cap (Row.lt_bump _ _).le
    (Row.bump_strictMono_exponent a (Nat.lt_succ_self l)) h

theorem skip_bump (h : a≤s) (l j : ℕ) : skip a l (bump s j)=bump (skip a l s) j := by
  rw [skip_high h,skip_high (h.trans (Row.lt_bump s j).le),Row.lift_bump h]

theorem skip_jump (p : a≤s) (q : a≤t) (l : ℕ) :
    Row.jump (skip a l s) (skip a l t)=Row.jump s t := by
  rw [skip_high p,skip_high q,Row.jump_lift p q]

theorem skip_coeff (a : Row) (l : ℕ) (s : Row) (h : l< i) :
    (skip a l s).coeff i=s.coeff i := by
  rcases lt_or_ge s a with e|e
  · rw [skip_low e]
  rcases lt_or_ge s (bump a (l+1)) with f|f
  · rw [skip_high e,Row.lift_high e f h,Row.coeff_bump_high h]
    exact Row.coeff_eq_of_jump_le (Row.jump_le_of_lt_bump e f) h
  rw [skip_reset f]

theorem equal_jump (e : s≤a) (u : a<bump s j) : bump a j=bump s j :=
  (Row.bump_eq_of_jump_le (Row.jump_le_of_lt_bump e u)).symm

#print axioms skip_coeff
#print axioms skip_strict
end
end YNext.TreeBook
