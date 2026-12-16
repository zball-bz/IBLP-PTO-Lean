import GapNext.TwinCrossing

/-! Verification of the entire two-child invariant for each actual branch of the seven-letter word. -/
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

namespace Seven
open OneY OneY.Numeric Native Blocks
open OneY.Star (B)
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem cap_rise (s : Star (chart n) (cols n) x y) :
    chart n 1 x y=1 ∧ chart n 0 y y=chart n 0 x x+1 := by
  have p := s.lt.trans s.last
  rcases classify s with ⟨rfl,rfl⟩|⟨m,rfl,rfl|rfl⟩
  · rw [(front (by decide) s.lt s.last).1,diag_front le_rfl s.last,diag_front (by decide) p]
    exact ⟨rfl,rfl⟩
  all_goals
    rw [same_block (by decide) (by decide) (by decide) s.last,
      same_block (by decide) le_rfl (by decide) s.last,
      same_block (by decide) le_rfl (by decide) p]
    exact ⟨rfl,rfl⟩

theorem small (s : Star (chart n) (cols n) x y) (w : chart n 0 x x=1) :
    x=0 ∧ y=1 := by
  rcases classify s with p|⟨m,rfl,_⟩
  · exact p
  rw [same_block (by decide) le_rfl (by decide) (s.lt.trans s.last)] at w
  exact False.elim ((by decide : (2:ℕ)≠1) w)

theorem child (s : Star (chart n) (cols n) x y) (l : y<b) (v : b<cols n) :
    chart n 0 y b≤1 := by
  rcases classify s with ⟨rfl,rfl⟩|⟨m,rfl,rfl|rfl⟩
  · rw [(front (by decide) l v).2]
    split <;> omega
  all_goals
    apply le_of_eq
    apply cheap_tail (by omega) l v
    intro i q
    unfold off offset at q
    omega

theorem second_form (e : Second (cols n) (chart n) z) : ∃ m, z=5+off m := by
  obtain ⟨a,t,e⟩ := e
  have := e.first.lt
  have := e.lt
  rcases classify e.last with ⟨rfl,rfl⟩|⟨m,rfl,rfl|rfl⟩ <;> first | omega | exact ⟨m,rfl⟩

theorem shape (n : ℕ) : Shape (cols n) (chart n) := by
  refine ⟨⟨scores_valid _ _ _,fun s => (cap_rise s).1,fun s => (cap_rise s).2,?_,
    fun {_ _} e {_} => child e,?_,?_,?_⟩,?_⟩
  · intro x y l v p t f g
    rcases lt_or_ge x 3 with e|e
    · rw [(front e l v).2] at p
      rw [(front e f (g.trans v)).2]
      split_ifs at * <;> omega
    exact positive e f (g.trans v)
  · intro x y e t f g _
    rcases classify e with ⟨rfl,rfl⟩|⟨m,rfl,rfl|rfl⟩ <;> try omega
    obtain rfl : t=4+off m := by omega
    refine ⟨⟨f,g.trans e.last,?_⟩,?_,fun _ _ => by omega⟩
    · rw [same_block (by decide) (by decide) (by decide) (g.trans e.last)]
      exact (show 0<1 by decide)
    rw [same_block (by decide) le_rfl (by decide) (f.trans (g.trans e.last))]
    exact (show 1<2 by decide)
  · intro x y e v t f g
    obtain ⟨rfl,rfl⟩ := small e v
    exact (show t=1 by omega).symm ▸ e
  · intro x y e h b l v p
    obtain ⟨rfl,rfl⟩ := small e h
    rw [(front (by decide) l v).2] at p
    have r : b=2 := by split at p <;> omega
    subst b
    refine ⟨rfl,?_⟩
    intro z f g
    rw [(front (by decide) f g).2,if_neg (by omega)]
  intro z e x f v _ p q
  obtain ⟨m,rfl⟩ := second_form e
  rcases lt_or_ge p 3 with h|h
  · rw [(front h (q.trans_lt f) v).2]
    split <;> omega
  apply le_of_eq
  apply cheap_tail h (q.trans_lt f) v
  intro i r
  unfold off offset at *
  omega

#print axioms shape
end Seven
end Twin
end GapStudy.GapNext.Leaf
