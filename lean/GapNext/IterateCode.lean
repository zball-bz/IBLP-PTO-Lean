import GapNext.IterateTrace

/-! Compile the finite relation test to a no-search program preserving the raw arithmetic interpretation. -/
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

def Compiled (c : Code) := NoSearch c ∧ ∀ x y, standard (indexOf c) x y ↔ T.valid x

theorem compile_active : ∃ c, T.Compiled c := by
  obtain ⟨c,p,t⟩ := compile_test (T.valid_pr.comp (Primrec.fst.comp Primrec.unpair))
  refine ⟨c,p,?_⟩
  intro x y
  rw [Raw.standardModel.test]
  change 1 ∈ c.eval (Nat.pair x y) ↔ _
  rw [t]
  simp [Nat.unpair_pair]

def vc := T.compile_active.choose
def tests := indexOf T.vc
def active : Raw.Pred := fun {_} _ _ {W} _ x => W T.tests x x

theorem recognizes (x : ℕ) : T.active S x ↔ T.valid x := T.compile_active.choose_spec.2 x x

theorem operational : Raw.PRPred T.active :=
  Raw.PR.id.rel Raw.PR.id T.compile_active.choose_spec.1

variable [LinearOrder N] [Zero N]
def order (R : RawModel W) := GuardKB.Lt (T.active R) (Raw.len R) (Raw.digit R)

def Implements (c : Code) := NoSearch c ∧
    (∀ x y, c.eval (Nat.pair x y)=Part.some (if T.order S x y then 1 else 0)) ∧
    ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
      (R : RawModel W), W (indexOf c)=T.order R

/- This compilation follows the guarded comparison in ACA/RawDescent.lean,
   Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0). Here nodes have their own
   varying program numbers and can have independent invisible witnesses. -/
theorem implements : ∃ c, T.Implements c := by
  obtain ⟨d,h,r⟩ := Raw.kb_pr T.operational
  have good {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
      (R : RawModel W) (x y : N) :
      R.run (Raw.bit d) (R.pair x y) R.one ↔ T.order R x y := by
    simp only [R.bit_iff d h,r,R.left_pair,R.right_pair,order]
  refine ⟨Raw.bit d,Raw.bit_noSearch h,?_,fun R => funext fun x => funext fun y =>
    propext ((R.test _ _ _).trans (good R x y))⟩
  intro x y
  apply Part.eq_some_iff.mpr
  split
  · next e => exact (good S _ _).mpr e
  next e => exact (S.bit_output d h (S.pair x y)).resolve_right (mt (good S x y).mp e)

def program := T.implements.choose
theorem program_pr : NoSearch T.program := T.implements.choose_spec.1
theorem program_iff (R : RawModel W) : W (indexOf T.program)=T.order R :=
  T.implements.choose_spec.2.2 R

#print axioms program_iff
end
end GapStudy.GapNext.Iterate.Spec
