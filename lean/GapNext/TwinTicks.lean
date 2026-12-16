import GapNext.TwinLocal

/-! Up to arbitrary preparations every local rank is nonincreasing on both copies. A paying second child has strictly smaller local rank in the left copy. -/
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

namespace Charge
variable {G : Gauge} (H : Charge D u c k j) (F : G.Fits (u+1) D)
include H F

theorem rightTick (s : Second (u+1) D z) (a : c≤z) :
    G.tracks (u+(u-c)+1) (D.copy c u k j) (old c u z) ∧
    G.localTick (u+(u-c)+1) (D.copy c u k j) (old c u z)=G.localTick (u+1) D z := by
  unfold Gauge.tracks Gauge.localTick
  rw [H.right_width s a]
  exact G.transfer (F.read s) (H.right_cells s a)

theorem earlierTick (s : Second (u+1) D z) (a : z<c) :
    G.tracks (u+(u-c)+1) (D.copy c u k j) z ∧
    G.localTick (u+(u-c)+1) (D.copy c u k j) z≤G.localTick (u+1) D z := by
  unfold Gauge.tracks Gauge.localTick
  have e := F.read s
  unfold Gauge.tracks at e
  rcases Nat.eq_zero_or_pos (D 0 z u) with r|r
  · rw [H.outside_width a r]
    exact G.restrict e le_rfl (H.outside_cells a r)
  have t := H.lt
  rw [H.local_width a r,inside_last (a.trans t).le r]
  rw [inside_last (a.trans t).le r] at e
  let i := c-(z+1)
  let v := u-(z+1)
  have p : z+1+i=c := by unfold i;omega
  have q : z+1+v=u := by unfold v;omega
  have h : Fire D (z+1+v) (z+1+i) k j := by rw [p,q];exact H.toFire
  have w := slice_fire h
  have l : u-z=v+1 := by omega
  rw [l] at e
  rw [l,show u+(u-c)-z=v+(v-i)+1 by omega,←q,←p,slice_copy]
  exact G.prepare e w

theorem leftTick (s : Second (u+1) D z) (l : z<u) :
    G.tracks (u+(u-c)+1) (D.copy c u k j) z ∧
    G.localTick (u+(u-c)+1) (D.copy c u k j) z≤G.localTick (u+1) D z := by
  rcases lt_or_ge z c with h|h
  · exact H.earlierTick F s h
  exact G.restrict (F.read s) (H.left_width s h l) (H.left_cells s h l)

theorem payerTick (s : Second (u+1) D c) :
    G.localTick (u+(u-c)+1) (D.copy c u k j) c<G.localTick (u+1) D c := by
  have p := H.left_end s le_rfl H.lt
  have f : width (u+(u-c)+1) (D.copy c u k j) c<width (u+1) D c := by
    rw [inside_last H.lt.le H.live];omega
  exact (G.transfer (G.trim (F.read s) f.le) (H.left_cells s le_rfl H.lt)).2.trans_lt (G.drops (F.read s) f)

theorem oldTick (s : Second (u+1) D z) :
    G.tracks (u+(u-c)+1) (D.copy c u k j) (old c u z) ∧
    G.localTick (u+(u-c)+1) (D.copy c u k j) (old c u z)≤G.localTick (u+1) D z := by
  rcases lt_or_ge z c with h|h
  · rw [old_of_lt h]
    exact H.earlierTick F s h
  have v := H.rightTick F s h
  exact ⟨v.1,v.2.le⟩

theorem fits : G.Fits (u+(u-c)+1) (D.copy c u k j) := by
  refine ⟨H.next,?_⟩
  intro z e
  rcases H.second_source e with ⟨l,p⟩|⟨w,rfl,p⟩
  · exact (H.leftTick F p l).1
  exact (H.oldTick F p).1

#print axioms fits
#print axioms payerTick
end Charge
end Twin
end GapStudy.GapNext.Leaf
