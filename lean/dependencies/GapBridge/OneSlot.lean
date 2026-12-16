import OneY.PairPTO.Simulation

/-!
The last band is queried at row zero only. The transition, scores
and width are the upstream operations without any truncation of data.
-/
namespace OneY.PairPTO
open Price (old)
variable {s n m l x y c u k j : Nat} {D E F : Scores} {e f : Nat → Nat}

inductive SingleTop (s n : Nat) (D : Scores) : Nat → Scores → (Nat → Nat) → Prop
  | refl : SingleTop s n D n D id
  | step {m : Nat} {E : Scores} {e : Nat → Nat} {c u k j : Nat} :
      SingleTop s n D m E e → c < u → u < m → k < s → j + 1 ≤ E k c u →
      (k+1<s ∨ j=0) → SingleTop s n D (m+(u-c)) (Scores.copy E c u k j) (old c u ∘ e)

def SingleRound (s n : Nat) (D : Scores) (m : Nat) (E : Scores) :=
  ∃ l G e, SingleTop s n D l G e ∧ m < l ∧ E=G

theorem SingleTop.normal (p : SingleTop s n D m E e) : Scores.Prepare s n D m E e := by
  induction p with
  | refl => exact .refl
  | step _ a b c d _ ih => exact .step ih a b c d

theorem SingleTop.one (cu : c<u) (h : u<n) (i : k<s) (p : j+1 ≤ D k c u)
    (q : k+1<s ∨ j=0) :
    SingleTop s n D (n+(u-c)) (Scores.copy D c u k j) (old c u) :=
  .step .refl cu h i p q

theorem SingleTop.trans (p : SingleTop s n D m E e) (q : SingleTop s m E l F f) :
    SingleTop s n D l F (f ∘ e) := by
  induction q with
  | refl => exact p
  | step _ a b c d u ih => exact .step ih a b c d u

theorem SingleTop.appendLast (p : SingleTop s n D m E e) :
    SingleTop s (n+1) D (m+1) E e := by
  induction p with
  | refl => exact .refl
  | @step m _ _ c u _ _ _ a b d l g ih =>
    rw [show m+(u-c)+1=m+1+(u-c) by omega]
    exact .step ih a (by omega) d l g

theorem SingleTop.before (p : SingleTop s n D m E e) (q : SingleRound s m E l F) :
    SingleRound s n D l F := by
  obtain ⟨t,G,f,u,w,v⟩ := q
  exact ⟨t,G,_,p.trans u,w,v⟩

theorem SingleRound.normal (q : SingleRound s n D m E) : Scores.Round s n D m E := by
  obtain ⟨t,G,f,u,w,v⟩ := q
  exact ⟨t,G,f,u.normal,w,v⟩

end OneY.PairPTO
