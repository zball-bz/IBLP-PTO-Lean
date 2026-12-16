import GapNext.TwinCeiling

/-! The rank of every native expression having the two-child geometry is strictly below the same first active endpoint. -/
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

open OneY OneY.Numeric Native
namespace Gauge
variable {G : Gauge}

theorem events (e : Events k j u D m E) (h : G.domain (u+1) D) :
    G.domain (m+1) E ∧ G.tick (m+1) E ≤ G.tick (u+1) D := by
  induction e with
  | stop => exact ⟨h,le_rfl⟩
  | step _ f ih =>
    have q := G.prepare ih.1 f
    exact ⟨q.1,q.2.trans ih.2⟩

theorem native {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (p : G.domain t.val.values.length D) : rho t ≤ G.tick t.val.values.length D := by
  generalize h : G.tick t.val.values.length D=α
  induction α using WellFoundedLT.induction generalizing t D with
  | ind α ih =>
    apply Dormant.from_steps
    intro w e
    have v := List.length_pos_iff.mpr (step_iff_nonempty.mp e).1
    let u := t.val.values.length-1
    have l : t.val.values.length=u+1 := by unfold u;omega
    obtain ⟨k,j,E,q,r,v⟩ := Dormant.native sh rd l e
    rw [l] at p h
    obtain ⟨s,a⟩ := events q p
    have g := Nat.lt_succ_self w.val.values.length
    have b := ((G.drops s g).trans_le a).trans_eq h
    exact (ih _ b v r (G.trim s g.le) rfl).trans_lt b
end Gauge

theorem shape_bound {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (d : Shape t.val.values.length D) : rho t<depth anchor := by
  obtain ⟨G,e,h⟩ := holds d
  exact (Gauge.native sh rd h).trans_lt ((G.bounded h).trans e)

#print axioms shape_bound
end Twin
end GapStudy.GapNext.Leaf
