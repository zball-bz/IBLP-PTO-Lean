import GapNext.ShutterGate

/-! Preservation of the low ancestor predicate for unrestricted terminal preparations. -/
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

namespace Shutter
open Latch
namespace Action
variable (H : Action D u c k j)
include H

theorem gate : Gate (u+(u-c)+1) (D.copy c u k j) := by
  intro p x y l r v g e
  rcases lt_or_ge y u with h|h
  · rw [Scores.copy,Score.copy_internal h] at g e
    rw [Scores.copy,Score.copy_internal (r.trans h)]
    exact H.dry.gate l r (h.trans H.un) g e
  obtain ⟨z,rfl,b,t⟩ := H.old_of_large h v
  by_cases f : c≤x ∧ x<u
  · rw [Scores.copy,Score.copy_internal f.2]
    rcases lt_or_ge p c with a|a
    · exact H.prior f.2 f.1 a b t g e
    have w := H.across f.2 b t e
    rw [Scores.copy,Score.copy_cross H.lt a (l.trans f.2) b,Score.seam] at g
    exact H.dry.gate l f.2 H.un (g.trans_le ((min_le_left ..).trans (min_le_right ..))) w
  have q : ∃ w, x=old c u w := by
    by_cases d : x<c
    · exact ⟨x,(old_of_lt d).symm⟩
    exact ⟨x-(u-c),by rw [old_of_ge (by omega)];omega⟩
  obtain ⟨w,rfl⟩ := q
  have wz := (monotone c u).lt_iff_lt.mp r
  have wv := (H.old_live wz.le).mp e
  by_cases a : c≤p ∧ p<u
  · have h : c≤w := by by_contra! d;rw [old_of_lt d] at l;omega
    exact H.returned a.1 a.2 b t h wz g wv
  have q : ∃ i, p=old c u i := by
    by_cases d : p<c
    · exact ⟨p,(old_of_lt d).symm⟩
    exact ⟨p-(u-c),by rw [old_of_ge (by omega)];omega⟩
  obtain ⟨i,rfl⟩ := q
  have iw := (monotone c u).lt_iff_lt.mp l
  rw [Scores.copy,Score.copy_old H.lt (iw.trans wz).le] at g
  rw [Scores.copy,Score.copy_old H.lt iw.le]
  exact H.lifted iw wz t g wv

#print axioms gate
end Action
end Shutter
end Twin
end GapStudy.GapNext.Leaf
