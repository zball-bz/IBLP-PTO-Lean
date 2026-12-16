import GapNext.ShutterDoor

/-! The exceptional last column may itself cross the boundary. In a prefix strictly longer than the boundary, movement through the interior is impossible. -/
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

theorem cleared (t : Seal (u+1) D p b) (s : b<u)
    (l : p < i) (q : i < b) : D 0 i u=0 :=
  Nat.eq_zero_of_not_pos fun h => s.ne (t.stop l q s.le H.un h).1.symm

theorem kept (t : Seal (u+1) D p b) (s : b<u) :
    Seal (u+(u-c)+1) (D.copy c u k j) p b := by
  have cu := H.lt
  have ab := t.lt
  constructor
  · exact ab
  · intro y l v
    rw [Scores.copy,Score.copy]
    by_cases h : y<u
    · rw [if_pos h]
      exact t.roof l (h.trans H.un)
    rw [if_neg h]
    rcases H.pivot t s.le with f|f
    · rw [if_neg (not_lt.mpr f),if_pos (ab.trans s),Score.seam,H.up_cap,
        Nat.zero_min,Nat.zero_min]
    rw [if_pos (ab.trans_le f)]
    exact t.roof (by omega) (by omega)
  intro i y l q r v h
  rcases lt_or_ge y u with w|w
  · rw [Scores.copy,Score.copy_internal w] at h
    obtain ⟨f,g,k⟩ := t.stop l q r (w.trans H.un) h
    rw [Scores.copy,Score.copy_internal w,Score.copy_internal w]
    exact ⟨f,g,k⟩
  obtain ⟨x,rfl,dx,vx⟩ := H.old_of_large w v
  exact False.elim ((H.across (q.trans s) dx vx h).ne' (H.cleared t s l q))

theorem moved (t : Seal (u+1) D p b) (e : Hazard (u+1) D z x p) (l : b≤x) :
    ∃ q, q≤old c u x ∧ Seal (u+(u-c)+1) (D.copy c u k j) (old c u p) q := by
  have s := l.trans (Nat.le_of_lt_succ e.last)
  have a := t.lt
  rcases H.pivot t s with g|g
  · refine ⟨old c u b,(monotone c u).monotone l,(monotone c u) a,?_,?_⟩
    · intro y d v
      have y₁ : u≤y := by rw [old_of_ge (g.trans a.le)] at d;omega
      obtain ⟨w,rfl,_,h⟩ := H.old_of_large y₁ v
      have b₁ := (monotone c u).le_iff_le.mp d
      rw [Scores.copy,Score.copy_old H.lt (a.le.trans b₁),
        Score.updated_above (Nat.le_of_lt_succ H.tier)]
      exact t.roof b₁ h
    intro i y f r d v u'
    have hi : u ≤ i := by rw [old_of_ge g] at f;omega
    obtain ⟨m,rfl,_,_⟩ := H.old_of_large hi (r.trans (d.trans_lt v))
    obtain ⟨w,rfl,_,h⟩ := H.old_of_large (hi.trans (r.le.trans d)) v
    have f₁ := (monotone c u).lt_iff_lt.mp f
    have r₁ := (monotone c u).lt_iff_lt.mp r
    have d₁ := (monotone c u).le_iff_le.mp d
    have n := r₁.le.trans d₁
    obtain ⟨v',i',y'⟩ := t.stop f₁ r₁ d₁ h ((H.old_live n).mp u')
    rw [Scores.copy,Score.copy_old H.lt n,Score.copy_old H.lt le_rfl]
    refine ⟨congrArg _ v',?_,y'.trans_le Score.updated_ge⟩
    rw [Score.updated,if_neg]
    · exact i'
    intro f
    exact (H.large e.second (g.trans e.left) f.1.1).not_ge (f.2.trans i')
  rw [old_of_lt (a.trans_le g)]
  exact ⟨b,l.trans (by unfold old;split <;> omega),H.kept t (g.trans_lt H.lt)⟩

#print axioms moved
end Action
end Shutter
end Twin
end GapStudy.GapNext.Leaf
