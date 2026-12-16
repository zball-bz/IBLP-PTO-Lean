import GapNext.NumericAgreement

/-! Use one variable code for both declared tests. The same fixed formula asks for a failure of induction over the domain-restricted relation. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


noncomputable section
def yes : Code := .comp .succ .zero

def request (Q : Declared.Order) : ℕ :=
  Nat.pair (Q.dom.getD (indexOf yes)) Q.rel

def Edge (R : Raw W) (e x y : N) : Prop :=
  read R (R.left e) x x ∧ read R (R.left e) y y ∧ read R (R.right e) x y

theorem accept (R : Raw W) (x : N) : W (indexOf yes) x x := by
  rw [R.test,yes,R.comp_eq]
  exact ⟨_,(R.zero_eq _ _).mpr rfl,(R.succ_eq _ _).mpr rfl⟩

theorem edge_fixed [Nonempty N] (m : ModelOf paBase W D) (p : Equations R) (Q : Declared.Order) :
    Edge R (num R (request Q)) = Descent.restrict W Q.dom Q.rel := by
  funext x y
  apply propext
  rw [Edge,request,←(good m R).paired,R.left_pair,R.right_pair,
    read_fixed m p,read_fixed m p,read_fixed m p,Descent.restrict]
  cases Q.dom with
  | none => simp only [Option.getD_none,Descent.inside,accept R,true_and]
  | some d => rfl

theorem code_edge : Expressed (fun R σ => Edge R (σ 2) (σ 1) (σ 0)) := by
  have x := Term.var 1
  have y := Term.var 0
  have e := Term.var 2
  exact (e.left.run (x.pair x) Term.zero.succ).and
    ((e.left.run (y.pair y) Term.zero.succ).and (e.right.run (x.pair y) Term.zero.succ))

def edge := code_edge.choose
def challenge : Formula :=
  .neg (.allSet 0 (.imp
    (.all 0 (.imp (.all 1 (.imp edge (.mem 1 0))) (.mem 0 0))) (.all 0 (.mem 0 0))))

theorem answer (R : Raw W) :
    challenge.Real W D σ ζ ↔ ¬Induct D (Edge R (σ 2)) := by
  have h := code_edge.choose_spec.2 R D
  simp (disch := decide) only [challenge,edge,Real,real_allSet,real_imp,real_all,h,update_self,
    update_of_ne,Induct]

theorem std_edge (Q : Declared.Order) :
    Edge Raw.standardModel (request Q)=Descent.restrict standard Q.dom Q.rel := by
  have eq (i x y : ℕ) : read Raw.standardModel i x y ↔ standard i x y := by
    rw [read,reference]
    exact (Code.evaln_complete : 1 ∈ (Denumerable.ofNat Code i).eval (Nat.pair x y) ↔ _)
  funext x y
  apply propext
  simp only [Edge,request,show Raw.standardModel.left=fun n => n.unpair.1 from rfl,
    show Raw.standardModel.right=fun n => n.unpair.2 from rfl,Nat.unpair_pair,eq,Descent.restrict]
  cases Q.dom with
  | none => simp only [Option.getD_none,Descent.inside,accept Raw.standardModel,true_and]
  | some d => rfl

#print axioms answer
end
end GapStudy.GapNext.Ceiling.Numeric
