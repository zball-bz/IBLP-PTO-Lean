import GapNext.LabelsBits

/-! A bounded run of witness choices answers every gate whose witness and numeral addresses lie in its domain. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N U : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {V : ℕ → U → U → Prop} {Y : N → U} {σ τ : ℕ → N}
  {e r x y z t a b m n : N} {i j k l : ℕ} {p q : Formula} {C : Schema}


def Enough (C : Schema) (R : Raw W) (V : ℕ → U → U → Prop)
    (D Y : N → U) (m : N) :=
  ∀ i, W lessIndex i m → Need C R V D Y i (Y i)

structure Given (C : Schema) (R : Raw W) (V : ℕ → U → U → Prop)
    (D : N → U) (e : N) : Prop where
  fixed : Tables.Satisfies V C.rules
  start : Test.At V C.zero (fun _ => D R.zero)
  step : ∀ r, Test.At V C.next (Test.step (D r) (D (R.S r)))
  fail : Test.At V C.fail (fun _ => D e)

theorem compose (Y : N → U) (σ : ℕ → N) (i : ℕ) (x : N) :
    Y ∘ update σ i x=update (Y ∘ σ) i (Y x) := by
  funext j
  by_cases h : j=i
  · subst j; simp
  simp [h]

variable {D : N → U}
theorem pointwise (A : Arithmetic R) (h : Enough C R V D Y m) (t : p∈C.nodes)
    (f : W lessIndex (C.fresh R p (values R r)) m) :
    C.Clause R (diagram C R V Y) (values R r) (R.right r) p := by
  have s := (C.closed p t).2
  cases p with
  | eq i j =>
    rw [Schema.Clause,A.truth_bit C V Y t,A.eq_bit]
    rfl
  | rel i j k =>
    rw [Schema.Clause,A.truth_bit C V Y t,A.rel_bit C V Y t]
    rfl
  | neg p =>
    rw [Schema.Clause,A.truth_bit C V Y t,A.truth_bit C V Y s]
    rfl
  | and p q =>
    rw [Schema.Clause,A.truth_bit C V Y t,A.truth_bit C V Y s.1,A.truth_bit C V Y s.2]
    rfl
  | ex i p =>
    rw [Schema.Clause,A.truth_bit C V Y t,A.truth_bit C V Y s,A.truth_bit C V Y s,
      compose,compose]
    exact ⟨(h _ f).2 _ t (R.left r) rfl,fun e => ⟨_,e⟩⟩
  | mem | exSet => exact (C.closed _ t).1.elim

theorem answer (A : Arithmetic R) (a : Given C R V D e) (h : Enough C R V D Y m) :
    Responses C R e m (diagram C R V Y) := by
  intro r z b s t p
  refine ⟨A.coherent_diagram _ _ _ _,fun q v => pointwise A h v (p q v),?_,?_,?_,?_⟩
  · intro q v
    exact (A.truth_bit _ _ _ (C.rules_in _ v) _).mpr (a.fixed _ v _ _ (fun _ => trivial))
  · rw [A.truth_bit _ _ _ C.zero_in,show Y ∘ (fun _ : ℕ => numer R R.zero) =
      (fun _ => D R.zero) by funext;exact ((h _ z).1 _ rfl).symm]
    exact a.start
  · rw [A.truth_bit _ _ _ C.step_in,Test.step,compose,
      show Y ∘ (fun _ : ℕ => numer R r)=(fun _ => D r) by funext;exact ((h _ b).1 _ rfl).symm,
      ←(h _ s).1 _ rfl]
    exact a.step r
  rw [A.truth_bit _ _ _ C.fail_in,show Y ∘ (fun _ : ℕ => numer R e) =
      (fun _ => D e) by funext;exact ((h _ t).1 _ rfl).symm]
  exact a.fail

#print axioms answer
end GapStudy.GapNext.Ceiling.Checker
