import GapNext.CheckerTags

/-! A fixed finite gate performs the coherence tests, all subformula checks and all root obligations at a given row. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


noncomputable section
namespace Build
variable (C : Schema)

def clause : Formula → Gate
  | .eq i j => (holds C (.eq i j) env).iff (same (env i) (env j))
  | .rel k i j => (holds C (.rel k i j) env).iff (rel (.const k) (env i) (env j))
  | .neg p => (holds C (.neg p) env).iff (holds C p env).neg
  | .and p q => (holds C (.and p q) env).iff ((holds C p env).and (holds C q env))
  | .ex i p => ((holds C (.ex i p) env).imp
      (holds C p (update env i (witness C (.ex i p) env)))).and
      ((holds C p (update env i (.right .row))).imp (holds C (.ex i p) env))
  | _ => Gate.ok.neg

def step := Test.step (numeral .row) (numeral (.succ .row))

def diagram : Gate :=
  agreement.and ((Gate.all (C.nodes.map (clause C))).and
    ((Gate.all (C.rules.map (fun p => holds C p env))).and
    ((holds C C.zero (fun _ => numeral (.const 0))).and
    ((holds C C.next step).and
    (holds C C.fail (fun _ => numeral .key))))))

def guard := (reserve (numeral (.const 0))).and ((reserve (numeral .row)).and
  ((reserve (numeral (.succ .row))).and (reserve (numeral .key))))

def evaluator := (diagram C).and
  ((Gate.all (C.nodes.map (fun p => reserve (witness C p env)))).and guard)

theorem decode_step :
    decode R e r step=Test.step (numer R r) (numer R (R.S r)) := by
  rw [step,Test.step,Test.step,decode_update]
  rfl

theorem clause_eval (p : Formula) :
    (clause C p).eval R e r B ↔ C.Clause R B (values R r) (R.right r) p := by
  have u (i : ℕ) : (env i).value R e r=values R r i := congrFun decode_env i
  cases p with
  | eq i j =>
    rw [clause,Gate.eval_iff,holds_eval,same_eval,decode_env,u,u]
    rfl
  | rel i j k =>
    rw [clause,Gate.eval_iff,holds_eval,rel_eval,decode_env,u,u]
    rfl
  | neg p => rw [clause,Gate.eval_iff,Gate.eval,holds_eval,holds_eval,decode_env]; rfl
  | and p q => rw [clause,Gate.eval_iff,Gate.eval,holds_eval,holds_eval,holds_eval,decode_env];rfl
  | ex i p =>
    simp only [clause,Gate.eval,Gate.eval_imp,holds_eval,decode_update,witness_value,decode_env,
      Addr.value,Schema.Clause]
  | mem | exSet => simp only [clause,Gate.eval,Schema.Clause,not_true_eq_false]

theorem mapped {X : Type} (l : List X) (f : X → Gate) :
    (Gate.all (l.map f)).eval R e r B ↔ ∀ a∈l, Gate.eval R e r B (f a) := by
  rw [Gate.eval_all,List.forall_mem_map]

theorem diagram_eval :
    (diagram C).eval R e r B ↔ C.Local R e r B := by
  simp only [diagram,Gate.eval,agreement_eval,mapped,clause_eval,holds_eval,decode_env,decode_step]
  exact ⟨fun ⟨x,y,z,u,v,w⟩ => ⟨x,y,z,u,v,w⟩,fun l =>
    ⟨l.consistent,l.localRule,l.axiomAt,l.init,l.advance,l.failed⟩⟩

theorem correct :
    (evaluator C).eval R e r B ↔ C.Local R e r B := by
  rw [evaluator,Gate.eval,diagram_eval,Gate.eval,mapped]
  exact and_iff_left ⟨fun _ _ => reserve_eval _,reserve_eval _,reserve_eval _,reserve_eval _,reserve_eval _⟩

theorem fit_component (l : List Gate) (v : (Gate.all l).fits R e r m)
    (t : Gate) (q : t∈l) : t.fits R e r m := by
  induction l with
  | nil => contradiction
  | cons h a ih =>
    rcases List.mem_cons.mp q with rfl|p
    · exact v.1
    exact ih v.2 p

theorem fits (v : (evaluator C).fits R e r m) (p : Formula) (q : p∈C.nodes) :
    W lessIndex (C.fresh R p (values R r)) m := by
  have t := reserve_fit (witness C p env) (fit_component _ v.2.1 _ (List.mem_map_of_mem q))
  rwa [witness_value,decode_env] at t

theorem base_fits (v : (evaluator C).fits R e r m) :
    W lessIndex (numer R R.zero) m ∧ W lessIndex (numer R r) m ∧
    W lessIndex (numer R (R.S r)) m ∧ W lessIndex (numer R e) m :=
  ⟨v.2.2.1.1,v.2.2.2.1.1,v.2.2.2.2.1.1,v.2.2.2.2.2.1⟩

#print axioms correct
end Build
end
end GapStudy.GapNext.Ceiling.Checker
