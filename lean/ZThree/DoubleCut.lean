import ThreeSort.Primitive
import Mathlib.Data.Rat.Lemmas

/-! An external countable dense chain suffices for cutting the
family domain. Each requirement can be checked at arbitrarily late
stages. Failed checks bound the entire resulting sequence. -/
namespace GapStudy.ThreeSort.Double
open Function
variable {M : Model} {k : Kind} {p q : Front} {ρ η : Env M} {r n m : ℕ}

theorem countableRat : Countable ℚ :=
  Function.Injective.countable (f:=fun x : ℚ => (x.num,x.den)) (fun _ _ e =>
    Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

theorem between {a b : ℚ} (h : a<b) : ∃ t, a<t ∧ t<b := by
  have k : 0<(2:ℚ) := by decide
  have m (x : ℚ) : x*2=x+x := by
    rw [show (2:ℚ)=1+1 by decide +kernel,Rat.mul_add,Rat.mul_one]
  refine ⟨(a+b)/2, (Rat.lt_div_iff k).mpr ?_, (Rat.div_lt_iff k).mpr ?_⟩
  · rw [m];exact Rat.add_lt_add_left.mpr h
  rw [m];exact Rat.add_lt_add_right.mpr h

structure Window where
  lo : ℚ
  hi : ℚ
  lt : lo<hi

def Move (P : ℚ → Prop) (A B : Window) :=
  A.lo<B.lo ∧ B.hi≤A.hi ∧ ∃ i, A.lo < i ∧
    (P i ∧ i<B.lo ∨ ¬P i ∧ B.hi=i)

theorem shift (P : ℚ → Prop) (A : Window) : ∃ B, Move P A B := by
  obtain ⟨i,l,h⟩ := between A.lt
  by_cases e : P i
  · obtain ⟨k,b,c⟩ := between h
    exact ⟨⟨k,A.hi,c⟩,l.trans b,le_rfl,i,l,.inl ⟨e,b⟩⟩
  obtain ⟨k,b,c⟩ := between l
  exact ⟨⟨k,i,c⟩,b,h.le,i,l,.inr ⟨e,rfl⟩⟩

variable {X : Type}

def Fair (P : X → ℚ → Prop) (f : ℕ → ℚ) :=
  StrictMono f ∧ ∀ x n, ∃ i, f n < i ∧ ((P x i ∧ ∃ k, i<f k) ∨ (¬P x i ∧ ∀ k, f k < i))

theorem fair_cut [Countable X] [Nonempty X] (P : X → ℚ → Prop) : ∃ f, Fair P f := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat X
  let target := fun n : ℕ => invFun e n.unpair.1
  choose next ok using fun n => shift (P (target n))
  let w : ℕ → Window := Nat.rec ⟨0,1,by decide⟩ next
  have action (n) : Move (P (target n)) (w n) (w (n+1)) := ok n _
  have rising : StrictMono (fun n => (w n).lo) := strictMono_nat_of_lt_succ fun n => (action n).1
  have falling : Antitone (fun n => (w n).hi) := antitone_nat_of_succ_le fun n => (action n).2.1
  refine ⟨_,rising,?_⟩
  intro x n
  let j := Nat.pair (e x) n
  have a : target j=x := by
    rw [show target j=invFun e (Nat.pair (e x) n).unpair.1 from rfl,
      Nat.unpair_pair];exact leftInverse_invFun he x
  obtain ⟨i,l,h⟩ := (action j).2.2
  rw [a] at h
  refine ⟨i,(rising.monotone (Nat.right_le_pair _ _)).trans_lt l,?_⟩
  rcases h with h|h
  · exact .inl ⟨h.1,j+1,h.2⟩
  refine .inr ⟨h.1,fun k => ?_⟩
  rcases le_or_gt k j with b|b
  · exact (rising.monotone b).trans_lt l
  exact (w k).lt.trans_le ((falling (Nat.succ_le_of_lt b)).trans_eq h.2)

#print axioms fair_cut
end GapStudy.ThreeSort.Double
