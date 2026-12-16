import GapNext.UniversalLaws

/-! A path through the guarded order has one fixed request and gives a descending function in that request's relation. Standard well-foundedness and the internal induction argument use the same check. -/
namespace GapStudy.GapNext.Ceiling.Universal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}


noncomputable section
variable [LinearOrder N] [Zero N] (R : RawModel W)

theorem law (h : Safe R.toRaw) {f : N → N}
    (p : ∀ k, ∃ x, active R x ∧ k≤Raw.len R x ∧ ∀ i, i<k → Raw.digit R x i=f i) (i : N) :
    W Checker.index (R.left (f 0)) (R.left (f 0)) ∧
    Numeric.Edge R.toRaw (R.left (f 0)) (R.right (f (R.M.S i))) (R.right (f i)) := by
  obtain ⟨x,d,l,q⟩ := p (R.M.S (R.M.S i))
  have a := R.M.lt_next (R.M.S i)
  have t := (R.M.lt_next i).trans a
  have w := h x i d (by rw [R.less,R.s];exact a.trans_le l)
  change W Checker.index (R.left (Raw.digit R x R.zero)) (R.left (Raw.digit R x R.zero)) ∧
    Numeric.Edge R.toRaw (R.left (Raw.digit R x R.zero)) (R.right (Raw.digit R x (R.S i)))
      (R.right (Raw.digit R x i)) at w
  rwa [R.z,R.s,q _ ((R.M.zero i).trans_lt t),q _ a,q _ t] at w

theorem induction (h : Safe R.toRaw)
    (f : ∀ i, W Checker.index i i → TI R.M (Numeric.Edge R.toRaw i)) : TI R.M (order R) := by
  refine GuardKB.of_noPath (Raw.admissible R operational) (Raw.len_fn R)
    (fun a b => Raw.digit_fn R a b) ?_
  rintro ⟨d,w,p⟩
  have z : Fn R.M R.right := by rw [R.fr];exact R.M.right_fn
  exact (f _ (law R h p 0).1).wo ⟨_,z.comp w,fun i => (law R h p i).2⟩

theorem strict : IsStrictTotalOrder N (order R) :=
  GuardKB.internal_strict (Raw.admissible R operational) (Raw.len_fn R)
    (fun a b => Raw.digit_fn R a b)

theorem ordinary : IsWellOrder ℕ (order S) := by
  have ti := induction S standard_safe (fun e p _ _ g i => (Standard.wf e p).induction i g)
  letI : IsStrictTotalOrder ℕ (order S) := strict S
  exact {wf := ⟨ti (Acc (order S)) trivial Acc.intro⟩}

def witness : Presentation := ⟨program,order S,implements.choose_spec.2.1,ordinary⟩

omit [LinearOrder N] [Zero N] in
theorem controls [Nonempty N] {D : (N → Prop) → Prop}
    (a : ModelOf numberTruth W D)
    (f : ∀ (R : Raw W) (i : N), W Checker.index i i → Induct D (Numeric.Edge R i)) :
    Induct D (W (indexOf program)) := by
  have m : ModelOf paBase W D := by
    refine ⟨a.existsSet,?_⟩
    intro p b
    cases b with
    | number h => exact a.base _ (.number (pa_correct _ h))
    | induction => exact a.base _ .induction
    | comp f v => exact a.base _ (.comp f v)
  intro P h prog x
  obtain ⟨u,o,z,s,p,_⟩ := m.pa
  obtain ⟨l,t,A,b⟩ := RawModel.of_raw u o z s p (m.ti_with h)
  have q : TI A.M (order A) := by
    apply induction A (safe _ (a.transfer P))
    intro i k B e r
    rw [Ad,b] at e
    exact f A.toRaw i k B (m.closed h e) r
  rw [←program_iff A] at q
  have g : Ad A.M P := by rw [Ad,b];exact Definable.predicate W P
  exact q P g prog x

#print axioms ordinary
#print axioms controls
end
end GapStudy.GapNext.Ceiling.Universal
