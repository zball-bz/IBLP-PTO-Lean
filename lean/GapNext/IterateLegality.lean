import GapNext.IterateCode

/-! The finite-code invariant is a first-order arithmetic statement. It survives the passage to each internal numeric sort. -/
namespace GapStudy.GapNext.Iterate.Spec
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
open Ceiling
open Ceiling.Universal (hit hit_pr S length entry entry_pr digit value_digit edge)
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}

noncomputable section
variable (T : Spec)

def Safe (R : Raw W) :=
  ∀ x i, W T.tests x x → W lessIndex (R.S i) (R.left x) →
    W T.index (R.left (digit R x R.zero)) (R.left (digit R x R.zero)) ∧
    Numeric.Edge R (R.left (digit R x R.zero))
      (R.right (digit R x (R.S i))) (R.right (digit R x i))

theorem standard_safe : T.Safe Raw.standardModel := by
  have z : Raw.standardModel.zero=0 := rfl
  have f : Raw.standardModel.left=fun x => x.unpair.1 := rfl
  have g : Raw.standardModel.right=fun x => x.unpair.2 := rfl
  have s : Raw.standardModel.S=fun i => i+1 := rfl
  have d : digit Raw.standardModel=entry := rfl
  have a : standard T.tests=fun x _ => T.valid x :=
    funext fun x => funext fun y => propext (T.compile_active.choose_spec.2 x y)
  intro x i p h
  rw [a] at p
  rw [standard_less,s] at h
  change i+1<length x at h
  rw [z,d,s,f,g]
  exact T.trace_sound (p i (Nat.lt_trans (Nat.lt_succ_self _) h) h)


open Numeric
theorem safe_pure : Expressed (fun R _ => T.Safe R) := by
  have z := Term.var 0
  have i := Term.var 1
  have c := (value_digit z Term.zero).left
  have w := (value_digit z i.succ).right
  have y := (value_digit z i).right
  have t := (z.rel z T.tests).imp ((i.succ.rel z.left lessIndex).imp
      ((c.rel c T.index).and (edge c w y)))
  apply ((t.all 1).all 0).iff
  intro N W R σ
  simp (disch := decide) only [Safe,update_self,update_of_ne]

theorem safe (r : Raw W) {P : N → Prop} (h : Transfer standard W P) : T.Safe r :=
  Checker.transfer T.safe_pure (fun _ => T.standard_safe) h r (fun _ => r.zero)

#print axioms safe
end
end GapStudy.GapNext.Iterate.Spec
