import GapNext.DormantShapes

/-! Preservation of every remote dormant block by a terminal low payment. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Dormant
open OneY OneY.Numeric Native
open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s h : ℕ} {β τ : Point (s+1)} {v t : ZeroY.Expr}

namespace Far
variable (w : Far u D) (f : Fire D u c 0 j)
include w f

theorem kept (s : Star D (u+1) x y) :
    Bud (u+(u-c)+1) (D.copy c u 0 j) x y := by
  have e := w.stem s
  have a := e.atOne
  have l := w.far s
  have t := f.lt
  have v := w.split f s
  refine ⟨a,?_,?_,?_,Barrier.next e.split (by omega) t _ _,?_⟩
  · rw [Scores.copy,Score.copy_internal (by omega)]
    exact e.top
  · rw [Scores.copy,Score.copy_internal (by omega)]
    exact e.floor
  · rw [Scores.copy,Score.copy_internal (by omega)]
    exact e.height
  intro i b m z p r
  rw [Scores.copy]
  by_cases n : b<u
  · rw [Score.copy_internal n]
    exact e.short m z p (by omega)
  rcases v with ⟨rfl,rfl⟩|v
  · rw [Score.copy,if_neg n,if_neg (by omega),if_pos (by omega),Score.seam,
      show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min]
    exact ⟨by decide,fun _ => rfl⟩
  rw [Score.copy,if_neg n,if_pos (by omega)]
  have q : x+2 < b-(u-c) := by omega
  rw [(e.short m z (by omega : i < b-(u-c)) (by omega)).2 q]
  exact ⟨by decide,fun _ => rfl⟩

theorem moved (s : Star D (u+1) x y) :
    Bud (u+(u-c)+1) (D.copy c u 0 j) (old c u x) (old c u y) ∧ old c u x+2<u+(u-c) := by
  have e := w.stem s
  have a := e.atOne
  have l := w.far s
  have t := f.lt
  rcases w.split f s with ⟨rfl,rfl⟩|q
  · refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · rw [old_of_ge (show c≤y by omega),old_cut t]; omega
    · rw [Scores.copy,Score.copy_old t s.lt.le,Score.updated_above (by decide)]
      exact e.top
    · rw [Scores.copy,Score.copy_old t le_rfl,Score.updated_above (by decide)]
      exact e.floor
    · rw [Scores.copy,Score.copy_old t le_rfl,Score.updated_above (by decide)]
      exact e.height
    · rw [old_cut t]
      intro i b m r g
      rw [Scores.copy,Score.copy,if_neg (by omega)]
      split
      · exact e.split (by assumption) (by omega) (by omega)
      rw [Score.seam,show Score.cap (D 0) u 0 0 0=0 from rfl,Nat.zero_min,Nat.zero_min]
    · rw [old_cut t]
      intro i b m r g v
      rw [Scores.copy,Score.copy,if_neg (by omega),if_neg (by omega),if_neg (by omega),
        Score.updated_above (by decide)]
      have a := e.short (show c < i-(u-c) by omega) (by omega)
        (show i-(u-c)<b-(u-c) by omega) (by omega)
      exact ⟨a.1,fun p => a.2 (by omega)⟩
    rw [old_cut t]; omega
  rw [old_of_lt (show x<c by omega),old_of_lt (show y<c by omega)]
  exact ⟨w.kept f s,by omega⟩

theorem next : Far (u+(u-c)) (D.copy c u 0 j) := by
  refine ⟨⟨f.valid w.valid,?_⟩,?_⟩
  · intro i b g
    rcases f.star g with ⟨_,a⟩|⟨v,d,rfl,rfl,a⟩
    · exact w.kept f a
    exact (w.moved f a).1
  intro i b g
  rcases f.star g with ⟨_,a⟩|⟨v,d,rfl,rfl,a⟩
  · have := w.far a
    omega
  exact (w.moved f a).2

#print axioms next
end Far
end Dormant
end GapStudy.GapNext.Leaf

