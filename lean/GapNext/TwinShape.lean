import GapNext.TwinInterval

/-! Preparations preserve both the two-child rule and low isolation of every second child. The latter prevents a foreign upper payer from modifying its interior. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Move
variable (H : Move D u c k j)
include H

theorem core : Core (u+(u-c)+1) (D.copy c u k j) :=
  ⟨H.next_ok,fun e => H.only_one e,fun e => H.rise e,fun a b c _ => H.interval a b c,
    fun {_ _} e {_} => H.low_child e,fun {_ _} e {_} => H.narrow e,fun {_ _} e v {_} => H.small e v,
    fun {_ _} e l {_} => H.last e l⟩

end Move
namespace Charge
variable (H : Charge D u c k j)
include H

theorem safe (s : Second (u+1) D z) (f : c≤z) (l : 0<k) :
    1<D 0 c c := by
  rcases f.lt_or_eq with a|rfl
  · exact H.d.no_bud (H.higher l) a (Nat.le_of_lt_succ s.last) s
  obtain ⟨_,_,s⟩ := s
  exact False.elim (l.ne (H.child s.last).1.symm)

theorem old_cheap (s : Second (u+1) D z) (l : z<x) (v : x<u+1) (e : 0<D 0 z x)
    (a : p≤z) : Score.updated (D 0) c u k 0 p x≤1 := by
  have w := H.localCheap s l v e a
  unfold Score.updated
  split
  · next h =>
    have := H.safe s (h.1.2.1.trans a) h.1.1
    omega
  exact w

theorem cheap (s : Second (u+(u-c)+1) (D.copy c u k j) z)
    (l : z<x) (v : x<u+(u-c)+1) (e : 0<D.copy c u k j 0 z x)
    (a : p≤z) : D.copy c u k j 0 p x≤1 := by
  have e₀ (r : x<u) (s : Second (u+1) D z) : D.copy c u k j 0 p x ≤ 1 := by
    rw [Scores.copy,Score.copy_internal r] at e ⊢
    exact H.localCheap s l (r.trans H.un) e a
  have cu := H.lt
  rcases lt_or_ge x u with r|r
  · apply e₀ r
    rcases H.second_source s with ⟨_,h⟩|⟨w,rfl,h⟩
    · exact h
    have h' : w<c := by by_contra f;rw [old_of_ge (not_lt.mp f)] at l;omega
    rwa [old_of_lt h']
  obtain ⟨y,rfl,b,q⟩ := H.old_of_large r v
  have m : ∃ w, z=old c u w ∧ Second (u+1) D w := by
    rcases H.second_source s with ⟨f,g⟩|p
    · rcases lt_or_ge z c with t|t
      · exact ⟨z,(old_of_lt t).symm,g⟩
      exact False.elim (e.ne' (H.no_cross g t f r v))
    exact p
  obtain ⟨w,rfl,h⟩ := m
  have g := (monotone c u).lt_iff_lt.mp l
  have d := (H.old_live g.le).mp e
  rcases lt_or_ge p c with t|t
  · rw [←old_of_lt (u:=u) t] at a ⊢
    have A := (monotone c u).le_iff_le.mp a
    rw [Scores.copy,Score.copy_old cu (A.trans g.le)]
    exact H.old_cheap h g q d A
  rcases lt_or_ge p u with f|f
  · have A : c≤w := by by_contra z;rw [old_of_lt (not_le.mp z)] at a;omega
    rw [Scores.copy,Score.copy_cross cu t f b,Score.seam]
    exact (min_le_right _ _).trans (H.old_cheap h g q d A)
  obtain ⟨i,rfl,_⟩ := H.old_of_large f (a.trans_lt (l.trans v))
  have A := (monotone c u).le_iff_le.mp a
  rw [Scores.copy,Score.copy_old cu (A.trans g.le)]
  exact H.old_cheap h g q d A

theorem interior (s : Second (u+1) D z) (a : c≤z) (l : z<x)
    (v : x<u+1) (e : 0<D 0 z x) (p : x≤y) (r : i<2) :
    D.copy c u k j i (old c u x) (old c u y)=D i x y := by
  rw [Scores.copy,Score.copy_old H.lt p]
  rcases le_or_gt k i with q|q
  · exact Score.updated_above q
  obtain rfl : i=0 := by have := H.tier;omega
  rw [Score.updated,if_neg]
  intro t
  have := H.safe s a q
  have := H.localCheap s l v e a
  have := t.1.2.2
  omega

theorem next : Shape (u+(u-c)+1) (D.copy c u k j) :=
  ⟨H.core,fun {_} s {_} l v e {_} => H.cheap s l v e⟩

#print axioms next
end Charge
end Twin
end GapStudy.GapNext.Leaf
