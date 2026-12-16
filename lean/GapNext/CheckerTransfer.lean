import GapNext.CheckerCompact

/-! Move the standard implication from a positive certificate test to a bounded collection of inconsistent gate checks. This transfer is purely first-order arithmetic. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


noncomputable section

theorem transfer {P : Numeric.Law} (v : Numeric.Expressed P)
    (h : ∀ σ, P Raw.standardModel σ)
    (a : Transfer standard W Q) (R : Raw W) (σ : ℕ → N) : P R σ := by
  obtain ⟨p,l,_,m⟩ := v.used h
  exact (m R (fun _ => True) σ (fun _ _ => False)).mp
    (number_valid a l _ _ (fun _ => trivial))

namespace Gate
variable (g : Gate)

theorem indexed : ∃ i, standard i=(fun e _ => g.denied e) :=
  standard_names _ (g.denied_re.comp Computable.fst)

def code := g.indexed.choose
theorem code_spec (e x : ℕ) : standard g.code e x ↔ g.denied e := by
  rw [code,g.indexed.choose_spec]

theorem formula_fit (i j k : ℕ) :
    Numeric.Expressed (fun R σ => g.fits R (σ i) (σ j) (σ k)) := by
  induction g with
  | atom t => exact (t.term i j).rel (Numeric.Term.var k) lessIndex
  | neg _ h => exact h
  | and _ _ h k => exact h.and k
  | ok => exact ((Numeric.Term.var i).graph i).iff fun _ _ => iff_true_intro rfl

theorem formula_eval (i j k : ℕ) :
    Numeric.Expressed (fun R σ => g.eval R (σ i) (σ j) (bits R (σ k))) := by
  induction g with
  | atom t =>
    apply ((((Numeric.Term.var k).pair (t.term i j)).rel Numeric.Term.zero.succ
      Raw.lookupIndex)).iff
    exact fun R σ => (R.lookup_graph _ _).trans eq_comm
  | neg _ h => exact h.neg
  | and _ _ h k => exact h.and k
  | ok => exact ((Numeric.Term.var i).graph i).iff fun _ _ => iff_true_intro rfl

theorem formula_reject :
    Numeric.Expressed (fun R σ => g.Reject R (σ 0)) := by
  have lt' := Numeric.in_rel lessIndex 3 1
  have c := (lt'.imp (g.formula_fit 0 3 2)).all 3
  have d := ((lt'.and (g.formula_eval 0 3 4).neg).ex 3).all 4
  apply (((c.and d).ex 2).ex 1).iff
  intro N W R σ
  simp (disch := decide) only [Reject,update_self,update_of_ne]

theorem unsatisfied (a : Transfer standard W Q) (R : Raw W) (e : N) (t : W g.code e e) :
    g.Reject R e := by
  have d := (Numeric.in_rel g.code 0 0).imp g.formula_reject
  exact transfer d (fun σ w => g.rejects ((g.code_spec _ _).mp w)) a R (fun _ => e) t

#print axioms unsatisfied
end Gate
end
end GapStudy.GapNext.Ceiling.Checker
