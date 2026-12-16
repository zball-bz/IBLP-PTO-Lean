import GapNext.LabelsAnswer

/-! On the standard natural numbers, ordinary finite extension suffices to refute a positive test in the presence of a model with a designated bad request. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N U : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {V : ℕ → U → U → Prop} {Y : N → U} {σ τ : ℕ → N}
  {e r x y z t a b m n : N} {i j k l : ℕ} {p q : Formula} {C : Schema}


theorem standard_arithmetic : Arithmetic Raw.standardModel :=
  ⟨Numeric.genuine,fun n => by
    cases n with
    | zero => exact .inl rfl
    | succ i => exact .inr ⟨i,rfl⟩⟩

theorem segment (C : Schema) (V : ℕ → U → U → Prop) (D : ℕ → U) (n : ℕ) :
    ∃ Y, Enough C Raw.standardModel V D Y n := by
  induction n with
  | zero =>
    exact ⟨D,fun i e => (standard_arithmetic.zero i e).elim⟩
  | succ n ih =>
    obtain ⟨Y,h⟩ := ih
    obtain ⟨v,w⟩ := choice standard_arithmetic C V D Y n
    have same (i) (l : standard lessIndex i n) : Y i=update Y n v i := by
      rw [standard_less] at l
      exact (update_of_ne l.ne _ _).symm
    refine ⟨update Y n v,?_⟩
    intro i l
    rw [standard_less] at l
    rcases (Nat.le_of_lt_succ l).lt_or_eq with b|rfl
    · have t : standard lessIndex i n := standard_less.symm ▸ b
      rw [←same i t]
      exact need_agree standard_arithmetic (h i t)
        (fun j q => same j (standard_arithmetic.ord.trans _ _ _ q t))
    rw [update_self]
    exact need_agree standard_arithmetic w same

theorem with_model {e : ℕ} {V : ℕ → U → U → Prop} {D : ℕ → U}
    (d : Given task.schema Raw.standardModel V D e) :
    ¬standard index e e := by
  intro h
  obtain ⟨n,m,w⟩ := (Gate.code_spec test _ _).mp h
  obtain ⟨Y,l⟩ := segment task.schema V D m
  have b := answer standard_arithmetic d l
  obtain ⟨i,p,a⟩ := pack (diagram task.schema Raw.standardModel V Y) m
  obtain ⟨r,t,q⟩ := w.2 i p
  have g := w.1 r t
  obtain ⟨v,f,k,j⟩ := Build.base_fits _ g
  apply q
  exact (Gate.agree g (Q:=diagram task.schema Raw.standardModel V Y) (by
    rw [standard_less]; exact a)).mpr
      ((Build.correct _).mpr (b r v f k j (Build.fits _ g)))

#print axioms with_model
end GapStudy.GapNext.Ceiling.Checker
