import GapNext.NumericEquations

/-! The one finite arithmetic premise is true in ordinary arithmetic. The two code variables in each equation range over every natural number. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


open Denumerable
noncomputable section

theorem genuine : Genuine Raw.standardModel where
  ord := by rw [standard_less];infer_instance
  zero := by rw [standard_less];exact fun _ => Nat.not_lt_zero _
  succ := by
    rw [standard_less]
    intro i j
    change ¬j < i+1 ↔ i<j
    omega
  pair := by
    intro x y
    rw [standard_less,PA.standard_add,PA.standard_mul,PA.standard_add,PA.standard_add,PA.standard_mul]
    change (x<y → _ = Nat.pair x y) ∧ (_ → _ = Nat.pair x y)
    simp [Nat.pair]
    omega

theorem represent (n : ℕ) : ∃ c : Code, num Raw.standardModel (indexOf c)=n :=
  ⟨ofNat Code n,(num_std _).trans (encode_ofNat n)⟩

theorem read_std (c : Code) (x y : ℕ) :
    Run Raw.standardModel (num Raw.standardModel (indexOf c)) x y ↔ Raw.standardModel.run c x y := by
  rw [num_std,fixed]

theorem standard_eq : Equations Raw.standardModel := by
  let R := Raw.standardModel
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun x y => (read_std .zero x y).trans (R.zero_eq x y)
  · exact fun x y => (read_std .succ x y).trans (R.succ_eq x y)
  · exact fun x y => (read_std .left x y).trans (R.left_eq x y)
  · exact fun x y => (read_std .right x y).trans (R.right_eq x y)
  · intro a b x y
    obtain ⟨c,rfl⟩ := represent a
    obtain ⟨d,rfl⟩ := represent b
    simp only [genuine.pair_code,read_std]
    exact R.pair_eq c d x y
  · intro a b x y
    obtain ⟨c,rfl⟩ := represent a
    obtain ⟨d,rfl⟩ := represent b
    simp only [genuine.comp_code,read_std]
    exact R.comp_eq c d x y
  · intro a b x y
    obtain ⟨c,rfl⟩ := represent a
    obtain ⟨d,rfl⟩ := represent b
    simp only [genuine.prec_code,read_std]
    exact R.prec_zero c d x y
  · intro a b x i y
    obtain ⟨c,rfl⟩ := represent a
    obtain ⟨d,rfl⟩ := represent b
    simp only [genuine.prec_code,read_std]
    exact R.prec_succ c d x i y
  intro a x m y
  obtain ⟨c,rfl⟩ := represent a
  simp only [seek_code,read_std]
  exact R.rfind_eq c x m y

theorem fixed_sentence : ∃ q, numberTruth q ∧ FormulaFor (fun R _ => Equations R) q :=
  equations.used (fun _ => standard_eq)

def sentence := fixed_sentence.choose
theorem true_sentence : numberTruth sentence := fixed_sentence.choose_spec.1
theorem accurate : FormulaFor (fun R _ => Equations R) sentence := fixed_sentence.choose_spec.2

#print axioms accurate
end
end GapStudy.GapNext.Ceiling.Numeric
