import GapBridge.SingleProgram

/-!
# One arithmetic iteration principle used for all towers

The number l records the depth of the predicate iteration. At row l+1
and band s, the induction predicate comes from row l and band s+1.
The formulas below do not depend on a choice of base program.
-/
namespace OmegaY.PTO.Gap.Tower
open OneY.PairPTO OneY.PairPTO.ACA Second
open Formula Function Raw
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {ρ : ℕ → N} {η : ℕ → N → Prop}

def row (A : Raw W) (Y : N → Prop) (l s x : N) := Y (A.pair l (A.pair s x))
def test (A : Raw W) (E : N → Prop) (s i y x : N) := E (A.pair (A.pair s (A.pair i y)) x)
def action (A : Raw W) (E : N → Prop) (s : N) (P : N → Prop) (i : N) :=
  ∀ x, ¬ P x → ∃ y, ¬ P y ∧ test A E s i y x

structure Iter (A : Raw W) (P E Y : N → Prop) : Prop where
  first : ∀ s x, row A Y A.zero s x ↔ P x
  step : ∀ l s i, row A Y (A.S l) s i ↔ action A E s (row A Y l (A.S s)) i

def Iteration (A : Raw W) (D : (N → Prop) → Prop) :=
  ∀ P, D P → ∀ E, D E → ∃ Y, D Y ∧ Iter A P E Y

def two (x y z : ℕ) : Formula := .and (.rel fstIndex z x) (.rel sndIndex z y)
def atRow (l s x : ℕ) : Formula :=
  .ex 10 (.ex 11 (.and (two s x 10) (.and (two l 10 11) (.mem 11 2))))
def atTest (s i y x : ℕ) : Formula :=
  .ex 10 (.ex 11 (.ex 12 (.and (two i y 10) (.and (two s 10 11)
    (.and (two 11 x 12) (.mem 12 1))))))
def equiv (p q : Formula) := (p.imp q).and (q.imp p)
def initial := all 0 (all 1 (all 2 ((rel zeroIndex 0 0).imp (equiv (atRow 0 1 2) (.mem 2 0)))))
def following := all 0 (all 1 (all 2 (all 3 (all 4
  (((rel succIndex 0 3).and (.rel succIndex 1 4)).imp
    (equiv (atRow 3 1 2)
      (all 5 ((atRow 0 4 5).neg.imp (.ex 6 (.and (atRow 0 4 6).neg (atTest 1 2 6 5)))))))))))

def iterate : Formula := allSet 0 (allSet 1 (.exSet 2 (initial.and following)))

theorem two_eval (A : Raw W) (x y z : ℕ) :
    (two x y z).Real W D ρ η ↔ ρ z = A.pair (ρ x) (ρ y) := by
  simp only [two,Real,A.fst_graph,A.snd_graph]
  exact ⟨fun ⟨p,q⟩ => by rw [p,q,A.pair_unpair],fun e =>
    ⟨by rw [e,A.left_pair],by rw [e,A.right_pair]⟩⟩

theorem row_eval (A : Raw W) (l s x : ℕ) (a : l<10) (b : s<10) (c : x<10) :
    (atRow l s x).Real W D ρ η ↔ row A (η 2) (ρ l) (ρ s) (ρ x) := by
  simp (disch := omega) only [atRow,two_eval A,Real,update_self,update_of_ne]
  simp [row]

theorem test_eval (A : Raw W) (s i y x : ℕ) (a : s<10) (b : i<10) (c : y<10) (d : x<10) :
    (atTest s i y x).Real W D ρ η ↔ test A (η 1) (ρ s) (ρ i) (ρ y) (ρ x) := by
  simp (disch := omega) only [atTest,two_eval A,Real,update_self,update_of_ne]
  simp [test]

theorem equiv_eval (p q : Formula) :
    (equiv p q).Real W D ρ η ↔ (p.Real W D ρ η ↔ q.Real W D ρ η) := by
  simp only [equiv,Real,real_imp,iff_iff_implies_and_implies]

theorem iter_eval (A : Raw W) :
    (initial.and following).Real W D ρ η ↔ Iter A (η 0) (η 1) (η 2) := by
  simp (disch := decide) only [initial,following,real_all,Real,real_imp,equiv_eval,
    row_eval A,test_eval A,A.zero_graph,A.succ_graph,update_self,update_of_ne]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨fun s x => p _ _ _ rfl,fun l s i => q _ _ _ _ _ ⟨rfl,rfl⟩⟩
  intro h
  constructor
  · rintro x s i rfl; exact h.first s i
  rintro l s i t u ⟨rfl,rfl⟩
  exact h.step l s i

theorem real_iteration (A : Raw W) :
    iterate.Real W D ρ η ↔ Iteration A D := by
  simp only [iterate,Iteration,real_allSet]
  refine forall_congr' (fun p => imp_congr_right (fun hp => forall_congr' (fun e =>
    imp_congr_right (fun he => exists_congr (fun y => and_congr Iff.rfl ?_)))))
  exact iter_eval A

#print axioms real_iteration
end OmegaY.PTO.Gap.Tower
