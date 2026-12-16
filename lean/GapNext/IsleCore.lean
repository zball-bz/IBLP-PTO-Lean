import GapNext.IsleTable

/-! The three- and four-column portions satisfy the same two-child condition. -/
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

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}
namespace Five
open OneY OneY.Numeric Native Blocks
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem at_star (s : Star (chart n) (cols n) x y) :
    (x=0 ∧ y=1 ∨ x=3 ∧ y≤5 ∨ Spawn x y) ∧ x<y ∧ chart n 1 x y=1 := by
  have w := s.hit
  rw [stars s.lt s.last] at w ⊢
  split
  · exact ⟨by assumption,s.lt,rfl⟩
  split at w <;> contradiction

theorem rise (s : Star (chart n) (cols n) x y) :
    chart n 0 y y=chart n 0 x x+1 := by
  have l := s.lt
  have a := s.last
  have b := l.trans a
  rcases (at_star s).1 with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨q,t,f⟩
  · rw [prefix_low (by decide) le_rfl a,prefix_low (by decide) le_rfl b]
    rfl
  · rw [prefix_low (by omega) le_rfl a,prefix_low (by decide) le_rfl b]
    rcases (show y=4 ∨ y=5 by omega) with rfl|rfl <;> rfl
  rw [tail_height (by omega) a,tail_height q b]
  split_ifs <;> omega

theorem tiny (s : Star (chart n) (cols n) x y) (l : chart n 0 x x=1) :
    x=0 ∧ y=1 := by
  rcases (at_star s).1 with h|⟨rfl,_⟩|⟨e,_⟩
  · exact h
  · rw [prefix_low (by decide) le_rfl (s.lt.trans s.last)] at l
    exact absurd l (by decide)
  rw [tail_height e (s.lt.trans s.last)] at l
  split at l <;> omega

theorem core (n : ℕ) : Core (cols n) (chart n) := by
  refine ⟨scores_valid _ _ _,fun e => (at_star e).2.2,fun e => rise e,?_,?_,?_,?_,?_⟩
  · intro x y p q r t a b
    rw [live p q] at r
    rw [live a (b.trans q)]
    omega
  · intro x y e b l v
    by_contra! w
    have := (at_star e).1
    have := e.lt
    rw [wide l v] at w
    unfold Spawn at *
    omega
  · intro x y s t a b _
    have q := (at_star s).1
    have d : 1<chart n 0 x x := by
      by_contra! l
      have : 0<chart n 0 x x := ((scores_valid (word (expand P n)) 2 (cols n)).layer (by decide : 0<2)).diag
        (s.lt.trans s.last)
      obtain ⟨rfl,rfl⟩ := tiny s (by omega)
      omega
    refine ⟨⟨a,b.trans s.last,?_⟩,d,fun _ _ => by unfold Spawn at q;omega⟩
    rw [stars a (b.trans s.last)]
    unfold Spawn at *
    split <;> omega
  · intro x y e h t a b
    obtain ⟨rfl,rfl⟩ := tiny e h
    exact (show t=1 by omega).symm ▸ e
  intro x y e h b a v t
  obtain ⟨rfl,rfl⟩ := tiny e h
  rw [live a v] at t
  obtain rfl : b=2 := by omega
  exact ⟨rfl,fun l v => Nat.eq_zero_of_not_pos fun h => by rw [live l v] at h;omega⟩

#print axioms core

end Five
end Isle
end Twin
end GapStudy.GapNext.Leaf
