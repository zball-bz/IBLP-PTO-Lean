import GapNext.FanSink

/-! The separation conditions are invariant through all terminal preparations and an arbitrary final truncation. -/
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

theorem zero_elementary (p : Star D (u+1) x y) (g : D 0 x x=1) (a : c≤y)
    (e : 0<D 0 y u) (l : y<u) : k=0 ∧ j=0 := by
  have cu := H.lt
  rcases Nat.eq_zero_or_pos k with rfl|w
  · rcases a.eq_or_lt with rfl|m
    · exact H.child p
    have z : c≤x := le_of_not_gt fun h => m.ne (H.forced p h a).1
    have t := H.sep.low.same_le z p.lt.le p.last
    rw [H.sep.full p,g] at t
    have v := H.sep.low.same m l H.un
    have f := H.fee
    rcases z.eq_or_lt with rfl|r
    · have := H.sep.low.bound cu H.un
      omega
    have := H.sep.low.strict r (p.lt.trans p.last)
    omega
  obtain rfl := H.only_source w a l e
  exact False.elim (w.ne (H.child p).1.symm)

theorem last (s : Star (D.copy c u k j) (u+(u-c)+1) x y)
    (l : D.copy c u k j 0 x x=1) (a : y<b) (r : b<u+(u-c)+1)
    (q : 0<D.copy c u k j 0 y b) :
    b=y+1 ∧ ∀ {z}, b<z → z<u+(u-c)+1 → D.copy c u k j 0 b z=0 := by
  rcases H.high_primary s with ⟨w,p⟩|⟨i,v,rfl,rfl,p⟩
  · rw [Scores.copy,Score.copy_internal (p.lt.trans w)] at l
    rcases lt_or_ge y c with t|t
    · rw [←old_of_lt (u:=u) t] at a q ⊢
      exact H.old_last p l a r q
    rw [Scores.copy,Score.copy] at q
    by_cases f : b<u
    · rw [if_pos f] at q
      have j := H.sep.last p l a (f.trans H.un) q
      exact ⟨j.1,H.frozen_sink f j.2⟩
    rw [if_neg f,if_neg (not_lt.mpr t),if_pos w,Score.seam] at q
    obtain ⟨rfl,rfl⟩ := H.zero_elementary p l t
      (q.trans_le ((min_le_left _ _).trans (min_le_right _ _))) w
    rw [show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min] at q
    omega
  exact H.old_last p (H.was_small p l).1 a r q

theorem next : Separated (u+(u-c)+1) (D.copy c u k j) :=
  ⟨H.next_ok,fun s => H.only_one s,fun s => H.rise s,
    fun {_ _} e {_ _} => H.separate e,fun {_ _} e {_} => H.low_child e,
    fun {_ _} e l {_} => H.small e l,fun {_ _} e l {_} => H.last e l⟩

#print axioms next
end Charge
end Fan
end GapStudy.GapNext.Leaf

