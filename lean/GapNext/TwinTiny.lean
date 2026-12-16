import GapNext.TwinCharge

/-! The case of a height-one payer remains isolated, including the one-column debt that can follow a child. -/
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

theorem low_child (s : Star (D.copy c u k j) (u+(u-c)+1) x y)
    (l : y<b) (v : b<u+(u-c)+1) : D.copy c u k j 0 y b ≤ 1 := by
  have cu := H.lt
  have un := H.un
  unfold Scores.copy
  rcases H.high_primary s with ⟨e,p⟩|⟨x',y',rfl,rfl,p⟩
  · by_cases t : b<u
    · rw [Score.copy_internal t]
      exact H.d.low_child p l (t.trans un)
    let w := b-(u-c)
    have a : c≤w := by unfold w;omega
    have r : b=old c u w := by rw [old_of_ge a];unfold w;omega
    rw [r]
    rcases lt_or_ge y c with q|q
    · rw [←old_of_lt (u:=u) q,Score.copy_old cu (by omega),Score.updated_frozen q]
      exact H.d.low_child p (by omega) (by unfold w;omega)
    rw [Score.copy_cross cu q e a,Score.seam]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (H.d.low_child p e un))
  by_cases t : b<u
  · have d : y'<c := by by_contra a;rw [old_of_ge (not_lt.mp a)] at l;omega
    rw [Score.copy_internal t,old_of_lt d]
    rw [old_of_lt d] at l
    exact H.d.low_child p l (t.trans un)
  let w := b-(u-c)
  have a : c≤w := by unfold w;omega
  have r : b=old c u w := by rw [old_of_ge a];unfold w;omega
  have m := (monotone c u).lt_iff_lt.mp (l.trans_eq r)
  rw [r,Score.copy_old cu m.le]
  exact H.old_child p m (by unfold w;omega)

theorem prefix_star (s : Star D (u+1) x y) (l : y<u) :
    Star (D.copy c u k j) (u+(u-c)+1) x y := by
  have := H.lt
  refine ⟨s.lt,by omega,?_⟩
  rw [Scores.copy,Score.copy_internal l]
  exact s.hit

theorem shifted (s : Star D (u+1) x y) :
    Star (D.copy c u k j) (u+(u-c)+1) (old c u x) (old c u y) := by
  have v := s.last
  refine ⟨monotone c u s.lt,by unfold old;split <;> omega,?_⟩
  rw [Scores.copy,Score.copy_old H.lt s.lt.le,Score.updated_above (Nat.le_of_lt_succ H.tier)]
  exact s.hit

theorem was_small (s : Star D (u+1) x y) (l : D.copy c u k j 0 (old c u x) (old c u x)=1) :
    D 0 x x=1 ∧ ¬Score.branch (D 0) c k 0 x := by
  have t := H.d.low.diag (s.lt.trans s.last)
  rw [H.height_shift (s.lt.trans s.last)] at l
  split at l
  · omega
  exact ⟨l,by assumption⟩

theorem small (s : Star (D.copy c u k j) (u+(u-c)+1) x y) (l : D.copy c u k j 0 x x=1)
    (f : x<a) (q : a≤y) : Star (D.copy c u k j) (u+(u-c)+1) x a := by
  have cu := H.lt
  rcases H.high_primary s with ⟨w,p⟩|⟨i,z,rfl,rfl,p⟩
  · rw [Scores.copy,Score.copy_internal (p.lt.trans w)] at l
    exact H.prefix_star (H.d.small p l f q) (q.trans_lt w)
  have t := (H.was_small p l).1
  by_cases b : a<c
  · rw [←old_of_lt (u:=u) b] at f q ⊢
    exact H.shifted (H.d.small p t ((monotone c u).lt_iff_lt.mp f)
      ((monotone c u).le_iff_le.mp q))
  rcases lt_or_ge a u with h|h
  · have e : i<c := by by_contra g;rw [old_of_ge (not_lt.mp g)] at f;omega
    have d : c≤z := by by_contra g;rw [old_of_lt (not_le.mp g)] at q;omega
    obtain rfl : c=z := by
      rcases d.lt_or_eq with f|rfl
      · exact False.elim ((H.d.reach d (Nat.le_of_lt_succ p.last) H.un H.live).ne'
          (H.d.tiny p t e f))
      rfl
    have y := (H.d.last p t cu H.un H.live).1
    rw [show a=c by omega,old_of_lt e]
    exact H.prefix_star p cu
  let b := a-(u-c)
  have g : c≤b := by unfold b;omega
  have e : a=old c u b := by rw [old_of_ge g];unfold b;omega
  rw [e] at f q ⊢
  exact H.shifted (H.d.small p t ((monotone c u).lt_iff_lt.mp f)
    ((monotone c u).le_iff_le.mp q))

theorem frozen_sink (v : b<u) (f : ∀ {z}, b<z → z<u+1 → D 0 b z=0) (m : b<z)
    (w : z<u+(u-c)+1) : D.copy c u k j 0 b z=0 := by
  have := H.lt
  rw [Scores.copy,Score.copy]
  split
  · exact f m (by omega)
  split
  · exact f (by omega) (by omega)
  rw [Score.seam,f v H.un,Nat.min_zero,Nat.zero_min]

theorem moved_sink (v : c≤b) (f : ∀ {z}, b<z → z<u+1 → D 0 b z=0) (m : old c u b<z)
    (w : z<u+(u-c)+1) : D.copy c u k j 0 (old c u b) z=0 := by
  have := H.lt
  rw [old_of_ge v] at m
  have e : z=old c u (z-(u-c)) := by rw [old_of_ge (by omega)];omega
  rw [e,Scores.copy,Score.copy_old H.lt (by omega)]
  exact Nat.eq_zero_of_not_pos fun p =>
    ((H.d.low.updated_pos (H.lt.trans H.un)).mp p).ne' (f (by omega) (by omega))

theorem old_last (p : Star D (u+1) x y) (g : D 0 x x=1) (m : old c u y<b)
    (w : b<u+(u-c)+1) (e : 0<D.copy c u k j 0 (old c u y) b) :
    b=old c u y+1 ∧ ∀ {z}, b<z → z<u+(u-c)+1 → D.copy c u k j 0 b z=0 := by
  have cu := H.lt
  by_cases h : b<u
  · have s : y<c := by by_contra a;rw [old_of_ge (not_lt.mp a)] at m;omega
    rw [old_of_lt s] at m e ⊢
    rw [Scores.copy,Score.copy_internal h] at e
    have a := H.d.last p g m (h.trans H.un) e
    exact ⟨a.1,H.frozen_sink h a.2⟩
  let v := b-(u-c)
  have a : c≤v := by unfold v;omega
  have q : b=old c u v := by rw [old_of_ge a];unfold v;omega
  rw [q] at m e ⊢
  have t := (monotone c u).lt_iff_lt.mp m
  rw [Scores.copy,Score.copy_old cu t.le] at e
  have m' := H.d.last p g t (by unfold v;omega)
    ((H.d.low.updated_pos (H.lt.trans H.un)).mp e)
  have l : c≤y := by
    by_contra w
    have r := m'.1
    have n : c=v := by omega
    exact H.live.ne' (n.symm ▸ m'.2 (n ▸ cu) H.un)
  exact ⟨by rw [old_of_ge a,old_of_ge l];have := m'.1;omega,H.moved_sink a m'.2⟩

theorem zero_elementary (p : Star D (u+1) x y) (g : D 0 x x=1) (a : c≤y)
    (e : 0<D 0 y u) (l : y<u) : k=0 ∧ j=0 := by
  have cu := H.lt
  rcases Nat.eq_zero_or_pos k with rfl|w
  · rcases a.eq_or_lt with rfl|m
    · exact H.child p
    have z : c≤x := le_of_not_gt fun h =>
      (H.d.reach a (Nat.le_of_lt_succ p.last) H.un H.live).ne' (H.d.tiny p g h m)
    have t := H.d.low.same_le z p.lt.le p.last
    rw [H.d.full p,g] at t
    have v := H.d.low.same m l H.un
    have f := H.fee
    rcases z.eq_or_lt with rfl|r
    · have := H.d.low.bound cu H.un
      omega
    have := H.d.low.strict r (p.lt.trans p.last)
    omega
  rcases a.lt_or_eq with f|rfl
  · obtain ⟨s,g',_⟩ := H.d.narrow (H.higher w) f l e
    obtain rfl := H.d.unique s p
    omega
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
      have j := H.d.last p l a (f.trans H.un) q
      exact ⟨j.1,H.frozen_sink f j.2⟩
    rw [if_neg f,if_neg (not_lt.mpr t),if_pos w,Score.seam] at q
    obtain ⟨rfl,rfl⟩ := H.zero_elementary p l t
      (q.trans_le ((min_le_left _ _).trans (min_le_right _ _))) w
    rw [show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min] at q
    omega
  exact H.old_last p (H.was_small p l).1 a r q

#print axioms last
end Move
end Twin
end GapStudy.GapNext.Leaf
