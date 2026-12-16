import ThreeSort.Primitive
import OneYTruth.ACA.Strong
import OneYTruth.OmegaPTO.FormulaRaw

/-! A literal search-free domain program for an initial segment.
It restricts the old domain even in arbitrary nonstandard models
of the arithmetic base. No appeal to arithmetic truth is needed. -/
namespace GapStudy.ThreeSort.Arithmetic.Primitive
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO OmegaY.PTO.Gap GapStudy.Fragments Nat.Partrec
open scoped Classical
variable {N : Type} {W : ℕ → N → N → Prop} {M : Model}
namespace Presented
variable (q : Presented) (i : ℕ)

def belowCode : Code := .comp q.relation_code (.pair .left (.const i))
def bothCode : Code := Raw.con q.domain_code (q.belowCode i)
def cutCode : Code := Raw.bit (q.bothCode i)

theorem below_search : NoSearch (q.belowCode i) :=
  ⟨q.relation_test.1,trivial,NoSearch.const i⟩

theorem both_search : NoSearch (q.bothCode i) :=
  Raw.con_noSearch q.domain_test.1 (q.below_search i)

theorem domain_cut [LinearOrder N] [Zero N] (R : RawModel W) (x y : N) :
    W (indexOf (q.cutCode i)) x y ↔ W (indexOf q.domain_code) x y ∧
      W (indexOf q.relation_code) x (Sentence.num R.toRaw i) := by
  have k : R.run (.const i) (R.pair x y) (Sentence.num R.toRaw i) := by
    rw [←R.graph,Sentence.graph_const R.toRaw i]
  have b := R.pair_eval (R.left_eval x y) k
  simp only [R.test]
  change R.run (Raw.bit (q.bothCode i)) _ R.one ↔ _
  rw [R.bit_iff _ (q.both_search i),bothCode,R.con_iff _ _ q.domain_test.1 (q.below_search i),
    belowCode,R.comp_eval b]
  rfl

theorem cut_decision : Decision (q.cutCode i) (fun x _ => q.domain x ∧ q.relation x i) := by
  refine ⟨Raw.bit_noSearch (q.both_search i),?_⟩
  intro x y
  let S := RawModel.standardModel
  have h : standard (indexOf (q.cutCode i)) x y ↔ q.domain x ∧ q.relation x i := by
    rw [q.domain_cut i S,q.domain_test.exact,q.relation_test.exact,show S.toRaw=Raw.standardModel from rfl,
      Sentence.num_nat]
  have m := h.symm.trans (S.test (q.cutCode i) x y)
  apply Part.eq_some_iff.mpr
  split
  · next g => exact m.mp g
  · next g => exact (S.bit_output _ (q.both_search i) (S.pair x y)).resolve_right (mt m.mpr g)

theorem cut_sub (u : Numeric M) (x : M.N)
    (h : M.pred (indexOf (q.cutCode i)) x x) : M.pred (indexOf q.domain_code) x x := by
  letI := M.num
  obtain ⟨O,ord,z,s,p,_⟩ := u.pa
  obtain ⟨P,e⟩ := u.existsSet
  obtain ⟨l,a,R,_⟩ := RawModel.of_raw O ord z s p (u.ti_with e)
  exact ((q.domain_cut i R x x).mp h).1

#print axioms cut_decision
#print axioms cut_sub
end Presented
end GapStudy.ThreeSort.Arithmetic.Primitive
