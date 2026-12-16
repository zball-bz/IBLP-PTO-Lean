import GapNext.FanStops

/-! The old face preserves every barrier. A new high payment inserts a fresh barrier exactly at its seam. -/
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

namespace Charge
variable (H : Charge D u c k j)
include H

theorem prefix_open (p : Open (u+(u-c)+1) (D.copy c u k j) a x)
    (l : x<u) : Open (u+1) D a x := by
  intro b g v
  exact p (H.copy_stop g (v.trans l.le)) v

theorem old_open (p : Open (u+(u-c)+1) (D.copy c u k j) (old c u a) (old c u x))
    (l : x<u+1) : Open (u+1) D a x := by
  intro b g v
  have bv := v.trans (Nat.le_of_lt_succ l)
  rcases lt_or_ge x c with e|e
  · rw [old_of_lt (g.lt.trans_le (v.trans e.le)),old_of_lt e] at p
    exact p (H.copy_stop g bv) v
  rcases H.shifted_stop g bv with t|t
  · exact p t (by rw [old_of_ge e];omega)
  exact p t (by rw [old_of_ge e];omega)

theorem barrier (w : 0<k) : Stop (u+(u-c)+1) (D.copy c u k j) c u := by
  have cu := H.lt
  constructor
  · exact cu
  · intro y l v
    rw [Scores.copy,Score.copy,if_neg (not_lt.mpr l),if_neg (lt_irrefl _),if_pos cu,
      Score.seam,H.up_cap,Nat.zero_min,Nat.zero_min]
  intro x y d t l v
  rw [Scores.copy,Score.copy,if_neg (not_lt.mpr l),if_neg (by omega),if_pos t,
    Score.seam,H.sep.separate (H.higher w) d t le_rfl H.un,Nat.min_zero,Nat.zero_min]

theorem seam_covered (a : c≤x) (e : x<u) (b : c≤y) :
    ¬Score.Full (D.copy c u k j 0) (u+(u-c)+1) x (old c u y) ∨
    ¬Open (u+(u-c)+1) (D.copy c u k j) x (old c u y) := by
  by_cases m : Score.Full (D.copy c u k j 0) (u+(u-c)+1) x (old c u y)
  · right
    have h := m.score
    rw [Scores.copy,Score.copy_cross H.lt a e b,Score.copy_internal e,Score.seam] at h
    have z := H.sep.low.diag (e.trans H.un)
    rcases Nat.eq_zero_or_pos k with rfl|w
    · have p := H.fee
      have f : D 0 x x ≤ j := by rw [←h];exact (min_le_left _ _).trans (min_le_left _ _)
      have q := H.sep.low.same_le a e.le H.un
      rcases a.lt_or_eq with d|rfl
      · have := H.sep.low.strict d (e.trans H.un)
        omega
      have := H.sep.low.bound H.lt H.un
      omega
    obtain rfl := H.only_source w a e (by omega)
    exact fun p => p (H.barrier w) (by rw [old_of_ge b]; have := H.lt;omega)
  exact .inl m

#print axioms barrier
#print axioms seam_covered
end Charge
end Fan
end GapStudy.GapNext.Leaf

