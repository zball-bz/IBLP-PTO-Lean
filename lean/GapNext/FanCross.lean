import GapNext.FanPositions

/-! A duplicated child truncates its former low links at row zero, which prevents a proper crossing. -/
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

theorem only_source (l : 0<k) (a : c≤x) (q : x<u) (w : 0<D 0 x u) : x=c :=
  a.eq_or_lt.resolve_right (fun m => w.ne' (H.sep.separate (H.higher l) m q le_rfl H.un)) |>.symm

theorem separate (s : Star (D.copy c u k j) (u+(u-c)+1) x y)
    (l : x<a) (m : a<y) (v : y≤b) (e : b<u+(u-c)+1) :
    D.copy c u k j 0 a b=0 := by
  have cu := H.lt
  have un := H.un
  have q := s.lt
  unfold Scores.copy
  rcases H.high_primary s with ⟨r,p⟩|⟨i,j',rfl,rfl,p⟩
  · by_cases t : b<u
    · rw [Score.copy_internal t]
      exact H.sep.separate p l m v (t.trans un)
    let b' := b-(u-c)
    have r₀ : c ≤ b' := by unfold b'; omega
    have h0 : b'<u+1 := by unfold b';omega
    have e₀ : b=old c u b' := by rw [old_of_ge r₀];unfold b';omega
    rw [e₀]
    rcases lt_or_ge a c with f|g
    · have s : y≤c := le_of_not_gt fun t => t.ne' (H.forced p (l.trans f) t.le).1.symm
      rw [←old_of_lt (u:=u) f,Score.copy_old cu (by omega),Score.updated_frozen f]
      exact H.sep.separate p l m (s.trans r₀) h0
    rw [Score.copy_cross cu g (m.trans r) r₀,Score.seam,
      H.sep.separate p l m r.le un,Nat.min_zero,Nat.zero_min]
  have dec : i<j' := p.lt
  rw [show u+(u-c)+1=u+1+(u-c) by omega] at e
  rcases Neighbour.rect (m.le.trans v) cu un e with e|⟨d,t,rfl,rfl,z,tn⟩|⟨w,rfl,f,g,h',_⟩
  · have small : j' < c := by
      by_contra z
      rw [old_of_ge (not_lt.mp z)] at v
      omega
    rw [old_of_lt (dec.trans small)] at l
    rw [old_of_lt small] at m v
    rw [Score.copy_internal e]
    exact H.sep.separate p l m v (e.trans un)
  · have j₁ := (monotone c u).lt_iff_lt.mp l
    have j₂ := (monotone c u).lt_iff_lt.mp m
    have j₃ := (monotone c u).le_iff_le.mp v
    rw [Score.copy_old cu z]
    exact Nat.eq_zero_of_not_pos fun p' => (H.sep.low.updated_pos (cu.trans un)).mp p' |>.ne'
      (H.sep.separate p j₁ j₂ j₃ tn)
  have small : i<c := by
    by_contra d;rw [old_of_ge (not_lt.mp d)] at l;omega
  have m' : c≤j' := by
    by_contra d;rw [old_of_lt (not_le.mp d)] at m;omega
  obtain ⟨_,rfl,rfl⟩ := H.forced p small m'
  rw [Score.copy_cross cu f g h',Score.seam,
    show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min]

#print axioms separate
end Charge
end Fan
end GapStudy.GapNext.Leaf

