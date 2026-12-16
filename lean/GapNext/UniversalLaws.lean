import GapNext.UniversalCode

/-! The only transferred tree law says that consecutive visible digits have certified edges for the request on the first digit. It is a fixed first-order assertion. -/
namespace GapStudy.GapNext.Ceiling.Universal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}


noncomputable section

def digit (R : Raw W) (x i : N) := R.lookup (R.pair (R.right x) i)

def Safe (R : Raw W) :=
  ∀ x i, W tests x x → W lessIndex (R.S i) (R.left x) →
    W Checker.index (R.left (digit R x R.zero)) (R.left (digit R x R.zero)) ∧
    Numeric.Edge R (R.left (digit R x R.zero))
      (R.right (digit R x (R.S i))) (R.right (digit R x i))

theorem standard_safe : Safe Raw.standardModel := by
  have z : Raw.standardModel.zero=0 := rfl
  have f : Raw.standardModel.left=fun x => x.unpair.1 := rfl
  have g : Raw.standardModel.right=fun x => x.unpair.2 := rfl
  have s : Raw.standardModel.S=fun i => i+1 := rfl
  have d : digit Raw.standardModel=entry := rfl
  have a : standard tests=fun x _ => valid x :=
    funext fun x => funext fun y => propext (compile_active.choose_spec.2 x y)
  intro x i p h
  rw [a] at p
  rw [standard_less,s] at h
  change i+1<length x at h
  rw [z,d,s,f,g]
  exact trace_sound (p i (Nat.lt_trans (Nat.lt_succ_self _) h) h)

open Numeric
variable {u v a : Value}

theorem lookup (p : Term u) : Term (fun R σ => R.lookup (u R σ)) :=
  p.applyFn (F:=fun R => R.lookup) fun i j => (in_rel Raw.lookupIndex i j).iff
    (fun R _ => (R.lookup_graph _ _).trans eq_comm)

theorem value_digit (p : Term u) (q : Term v) :
    Term (fun R σ => digit R (u R σ) (v R σ)) := lookup (p.right.pair q)

theorem edge (h : Term a) (p : Term u) (q : Term v) :
    Expressed (fun R σ => Edge R (a R σ) (u R σ) (v R σ)) :=
  (h.left.run (p.pair p) Term.zero.succ).and
    ((h.left.run (q.pair q) Term.zero.succ).and (h.right.run (p.pair q) Term.zero.succ))

theorem safe_pure : Expressed (fun R _ => Safe R) := by
  have z := Term.var 0
  have i := Term.var 1
  have c := (value_digit z Term.zero).left
  have w := (value_digit z i.succ).right
  have y := (value_digit z i).right
  have t := (z.rel z tests).imp ((i.succ.rel z.left lessIndex).imp
      ((c.rel c Checker.index).and (edge c w y)))
  apply ((t.all 1).all 0).iff
  intro N W R σ
  simp (disch := decide) only [Safe,update_self,update_of_ne]

theorem safe (r : Raw W) {P : N → Prop} (h : Transfer standard W P) : Safe r :=
  Checker.transfer safe_pure (fun _ => standard_safe) h r (fun _ => r.zero)

#print axioms safe
end
end GapStudy.GapNext.Ceiling.Universal
