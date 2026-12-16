import GapNext.BroadContacts

/-! Each of the repeated groups has two upper hubs. Outer senders preserve the interval rule at both sides of every group. -/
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

namespace Broad
open Latch
namespace Sixteen
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem rise (s : Star (chart n) (cols n) x y) :
    chart n 1 x y=1 ∧ chart n 0 y y=chart n 0 x x+1 := by
  have p := s.lt.trans s.last
  have v := s.last
  rcases stars s with ⟨rfl,rfl⟩|⟨m,r,a⟩
  · rw [(front (by decide) s.lt s.last).1,front_height le_rfl s.last,front_height (by decide) p]
    exact ⟨rfl,rfl⟩
  rcases (show (x=3+off m ∧ (y=4+off m ∨ y=5+off m)) ∨
      (x=7+off m ∧ (y=8+off m ∨ y=9+off m)) by omega) with
    ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  all_goals
    rw [same_block (by decide) (by decide) (by decide) v,
      same_block (by decide) le_rfl (by decide) v,same_block (by decide) le_rfl (by decide) p]
    exact ⟨rfl,rfl⟩

theorem low_child (s : Star (chart n) (cols n) x y) (l : y<b) (v : b<cols n) :
    chart n 0 y b≤1 := by
  by_contra! h
  obtain ⟨m,p,_⟩ := wide l v h
  rcases stars s with ⟨rfl,rfl⟩|⟨w,a,q⟩
  · omega
  unfold off offset at p a
  omega

theorem tiny (s : Star (chart n) (cols n) x y) (l : chart n 0 x x=1) :
    x=0 ∧ y=1 := by
  rcases stars s with g|⟨m,f,_⟩
  · exact g
  exact ((hub f (s.lt.trans s.last)).ne l.symm).elim

theorem core (n : ℕ) : Core (cols n) (chart n) := by
  refine ⟨scores_valid _ _ _,fun e => (rise e).1,fun e => (rise e).2,?_,
    fun {_ _} e {_} => low_child e,?_,?_,?_⟩
  · intro x y p q r t a b
    rcases lt_or_ge x 3 with f|f
    · rw [(front f p q).2] at r
      rw [(front f a (b.trans q)).2]
      split_ifs at * <;> omega
    obtain ⟨m,z,e,v,rfl⟩ := decompose f
    rw [positive e v p q] at r
    rw [positive e v a (b.trans q)]
    omega
  · intro x y s t a b _
    rcases stars s with g|⟨m,h,p⟩
    · omega
    refine ⟨⟨a,b.trans s.last,?_⟩,hub h (s.lt.trans s.last),fun _ _ => by omega⟩
    rcases h with rfl|rfl
    · obtain rfl : t=4+off m := by omega
      rw [same_block (by decide) (by decide) (by decide) (b.trans s.last)]
      exact (show 0<1 by decide)
    obtain rfl : t=8+off m := by omega
    rw [same_block (by decide) (by decide) (by decide) (b.trans s.last)]
    exact (show 0<1 by decide)
  · intro x y s l t a b
    obtain ⟨rfl,rfl⟩ := tiny s l
    exact (show t=1 by omega).symm ▸ s
  intro x y s l b p v q
  obtain ⟨rfl,rfl⟩ := tiny s l
  rw [(front (by decide) p v).2] at q
  obtain rfl : b=2 := by split at q <;> omega
  refine ⟨rfl,?_⟩
  intro z a b
  rw [(front (by decide) a b).2,if_neg (by omega)]

#print axioms core
end Sixteen
end Broad
end Twin
end GapStudy.GapNext.Leaf
