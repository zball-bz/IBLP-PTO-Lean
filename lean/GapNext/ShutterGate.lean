import GapNext.ShutterCore

/-! A second low row reaching a target still reaches all its low ancestors further to the right. The only new comparison concerns a crossing seam. -/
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

theorem lifted (l : p<x) (r : x<y) (v : y<u+1)
    (a : 1<Score.updated (D 0) c u k 0 p y) (e : 0<D 0 x y) :
    1<Score.updated (D 0) c u k 0 p x := by
  by_cases f : 1<D 0 p y
  · exact (H.dry.gate l r v f e).trans_le Score.updated_ge
  have z := (H.d.low.updated_pos (H.lt.trans H.un)).mp ((by decide : 0<1).trans a)
  have b := H.d.interval (l.trans r) v z l r
  unfold Score.updated at a ⊢
  split at a
  · next s => rw [if_pos ⟨s.1,by omega⟩];omega
  omega

theorem prior (x₀ : x<u) (a : c≤x) (b : p<c) (v : c≤y) (l : y<u+1)
    (g : 1<D.copy c u k j 0 p (old c u y))
    (e : 0<D.copy c u k j 0 x (old c u y)) : 1<D 0 p x := by
  have w := H.across x₀ v l e
  rw [← old_of_lt (u:=u) b,Scores.copy,Score.copy_old H.lt (b.le.trans v),
    Score.updated_frozen b] at g
  have a' : 0<D 0 c y := by
    rw [Scores.copy,Score.copy_cross H.lt a x₀ v,Score.seam] at e
    exact (H.d.low.updated_pos (H.lt.trans H.un)).mp (e.trans_le (min_le_right ..))
  have q := Gate.ancestor H.dry.gate b v l g a'
  rcases a.lt_or_eq with f|rfl
  · have k' : 1<D 0 c u := by
      rcases Nat.eq_zero_or_pos k with rfl|t
      · rw [Scores.copy,Score.copy_cross H.lt f.le x₀ v,Score.seam] at e
        have r : 0<j := e.trans_le ((min_le_left ..).trans (min_le_left ..))
        exact (Nat.succ_lt_succ r).trans_le H.fee
      rw [H.d.full (H.higher t)]
      exact q.trans (H.d.low.strict b (H.lt.trans H.un))
    have h := H.d.low.same b H.lt H.un
    exact H.dry.gate (b.trans f) x₀ H.un (by omega) w
  exact q

theorem returned (a : c≤p) (f : p<u) (b : c≤y) (v : y<u+1)
    (l : c≤x) (r : x<y) (z : 1<D.copy c u k j 0 p (old c u y)) (e : 0<D 0 x y) :
    1<D.copy c u k j 0 p (old c u x) := by
  rw [Scores.copy,Score.copy_cross H.lt a f b,Score.seam,lt_min_iff] at z
  rw [Scores.copy,Score.copy_cross H.lt a f l,Score.seam,lt_min_iff]
  refine ⟨z.1,?_⟩
  rcases l.lt_or_eq with d|rfl
  · exact H.lifted d r v z.2 e
  apply z.2.trans_le
  have := H.d.low.bound_le b v
  unfold Score.updated
  split_ifs <;> first | omega | grind

end Action
end Shutter
end Twin
end GapStudy.GapNext.Leaf
