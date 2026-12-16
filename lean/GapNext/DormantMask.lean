import GapNext.DormantFire

/-! Switching off the upper band on an initial segment, preserving all low charges. -/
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

def mask (P : ℕ → Bool) (D : Scores) : Scores := fun i x y =>
  if i=1 ∧ P x ∧ x≠y then 0 else D i x y
abbrev blank (D : Scores) := mask (fun _ => true) D
abbrev active (h : ℕ) (D : Scores) := mask (fun x => decide (x<h)) D
variable {P : ℕ → Bool}

theorem low (P : ℕ → Bool) (D : Scores) : mask P D 0 = D 0 := by
  funext x y; simp [mask]

theorem mask_valid (p : D.Valid 2 n) (P : ℕ → Bool) : (mask P D).Valid 2 n := by
  constructor
  · intro i e
    rcases (show i=0 ∨ i=1 from by omega) with rfl|rfl
    · rw [low]
      exact p.layer (by decide)
    let w := p.layer (by decide : 1<2)
    refine ⟨?_,?_,?_,?_⟩
    · intro x l
      simpa only [mask,ne_eq,not_true_eq_false,and_false,if_false] using w.diag l
    · intro x y a l
      simp only [mask,a.ne,ne_eq,not_true_eq_false,and_false,if_false]
      split <;> first | exact Nat.zero_le _ | exact w.bound a l
    · intro x y a l
      simp only [mask,a.ne,ne_eq,not_true_eq_false,and_false,if_false]
      split <;> first | exact w.diag l | exact w.strict a l
    intro x y z a b l
    simp only [mask,ne_eq,a.ne,b.ne,(a.trans b).ne,true_and]
    split_ifs <;> first | rfl | rw [Nat.min_zero,Nat.min_zero] | exact w.same a b l
  intro i j x y a b e l s
  obtain rfl : i=0 := by omega
  rw [low]
  unfold mask at s
  split at s
  · omega
  exact p.lower a b e l s

theorem blank_ok (p : D.Valid 2 n) : Diagram n (blank D) := by
  have e {x y} (s : Star (blank D) n x y) : False := by
    have := s.hit
    unfold blank mask at this
    rw [if_pos ⟨rfl,rfl,s.lt.ne⟩] at this
    omega
  exact ⟨mask_valid p _,fun s => (e s).elim,fun s => (e s).elim,fun s => (e s).elim⟩

theorem mask_commute (l : c < u) (z : Score.cap (D 1) u k j 1=0) (a : k<2)
    (P : ℕ → Bool) (fixed : ∀ x, P (orig c u x)=P x) :
    (mask P D).copy c u k j = mask P (D.copy c u k j) := by
  funext i x y
  by_cases t : i=1
  · subst i
    have d : Score.cap (mask P D 1) u k j 1=0 := by
      simpa only [Score.cap,if_neg (show ¬1<k by omega)] using z
    change Score.copy _ _ _ _ _ _ _ _ = if (1=1 ∧ P x ∧ x≠y) then 0
      else Score.copy (D 1) c u k j 1 x y
    by_cases h : y<u
    · rw [Score.copy_internal h,Score.copy_internal h]
      rfl
    unfold Score.copy
    rw [if_neg h,if_neg h]
    by_cases e : x<c
    · rw [if_pos e,if_pos e]
      simp only [mask,ne_eq,show x≠y by omega,show x≠y-(u-c) by omega]
    rw [if_neg e,if_neg e]
    by_cases r : x<u
    · rw [if_pos r,if_pos r,Score.seam,Score.seam,d,z]
      simp
    rw [if_neg r,if_neg r,Score.updated_above (by omega),Score.updated_above (by omega)]
    have t := fixed x
    rw [orig,if_neg r] at t
    simp only [mask,t,ne_eq,show x-(u-c)=y-(u-c) ↔ x=y by omega]
  have w : mask P D i = D i := by funext a b;simp [mask,t]
  rw [Scores.copy,w]
  simp only [mask,t,false_and,if_false,Scores.copy]

#print axioms mask_commute
end Dormant
end GapStudy.GapNext.Leaf

