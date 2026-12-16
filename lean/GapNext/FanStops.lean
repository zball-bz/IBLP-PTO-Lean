import GapNext.FanSeparated

/-! A barrier at b protects the price of the hub a. No high edge of a and no low edge from its proper interior crosses the barrier. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Fan
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

structure Stop (n : ℕ) (D : Scores) (a b : ℕ) : Prop where
  lt : a<b
  high : ∀ {y}, b≤y → y<n → D 1 a y=0
  low : ∀ {x y}, a<x → x<b → b≤y → y<n → D 0 x y=0

def Open (n : ℕ) (D : Scores) (a x : ℕ) :=
  ∀ {b}, Stop n D a b → b≤x → False

theorem Open.trim (r : Open m D a x) (l : m≤n) : Open n D a x := by
  intro b e v
  exact r ⟨e.lt,fun p h => e.high p (h.trans_le l),
    fun i j p h => e.low i j p (h.trans_le l)⟩ v

theorem StarOpen (s : Star D n a y) (l : x≤y) : Open n D a x :=
  fun t e => s.hit.ne' (t.high (e.trans l) s.last)

namespace Charge
variable (H : Charge D u c k j)
include H

theorem cut_side (t : Stop (u+1) D a b) (s : b≤u) : c≤a ∨ b≤c := by
  rcases le_or_gt c a with h|h
  · exact .inl h
  exact .inr (le_of_not_gt fun z => H.live.ne' (t.low h z s H.un))

theorem copy_stop (t : Stop (u+1) D a b) (s : b≤u) :
    Stop (u+(u-c)+1) (D.copy c u k j) a b := by
  have cu := H.lt
  have ab := t.lt
  constructor
  · exact ab
  · intro y l v
    rw [Scores.copy,Score.copy]
    by_cases h : y<u
    · rw [if_pos h]
      exact t.high l (h.trans H.un)
    rw [if_neg h]
    rcases H.cut_side t s with f|f
    · rw [if_neg (not_lt.mpr f),if_pos (ab.trans_le s),Score.seam,H.up_cap,
        Nat.zero_min,Nat.zero_min]
    rw [if_pos (ab.trans_le f)]
    exact t.high (by omega) (by omega)
  intro x y f r l v
  rw [Scores.copy,Score.copy]
  by_cases h : y<u
  · rw [if_pos h]
    exact t.low f r l (h.trans H.un)
  rw [if_neg h]
  rcases H.cut_side t s with d|d
  · rw [if_neg (by omega),if_pos (r.trans_le s),Score.seam,t.low f r s H.un,
      Nat.min_zero,Nat.zero_min]
  rw [if_pos (r.trans_le d)]
  exact t.low f r (by omega) (by omega)

theorem shifted_stop (t : Stop (u+1) D a b) (s : b≤u) :
    Stop (u+(u-c)+1) (D.copy c u k j) (old c u a) (b+(u-c)) ∨
    Stop (u+(u-c)+1) (D.copy c u k j) (old c u a) b := by
  have cu := H.lt
  have ab := t.lt
  rcases H.cut_side t s with f|f
  · left
    constructor
    · rw [old_of_ge f];omega
    · intro y l v
      rw [old_of_ge f,Scores.copy,Score.copy,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),Score.updated_above (Nat.le_of_lt_succ H.tier),Nat.add_sub_cancel]
      exact t.high (by omega) (by omega)
    intro x y p q l v
    rw [old_of_ge f] at p
    rw [Scores.copy,Score.copy,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact Nat.eq_zero_of_not_pos fun h => ((H.sep.low.updated_pos (cu.trans H.un)).mp h).ne'
      (t.low (by omega) (by omega) (by omega) (by omega))
  right
  rw [old_of_lt (ab.trans_le f)]
  exact H.copy_stop t s

#print axioms copy_stop
end Charge
end Fan
end GapStudy.GapNext.Leaf

