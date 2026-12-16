import GapNext.IterateNormalize

/-! A finite checking problem need only entail the open theory under consideration and supply the arithmetic head. Its standard witnesses can be supplied separately. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling


structure Spec where
  list : List Formula
  pure : ∀ p∈list, p.firstOrder
  theory : Set Formula
  read : ∀ {X : Type} {W : ℕ → X → X → Prop} [Nonempty X], Tables.Satisfies W list →
    Nonempty (HeadData W) ∧ ∀ p∈theory, Valid W (fun _ => True) p

def standardCut (n : ℕ) : Spec where
  list := Outer.list n
  pure _ := Outer.pure
  theory := loose (n+1)
  read := by
    intro X W h t
    have a := (Outer.exact.mp t)
    have b : ∀ p∈loose (n+1), Valid W (fun _ => True) p := fun _ u => a _ (.inr u)
    obtain ⟨M,_⟩ := (loose_models _).mp b
    exact ⟨⟨M.toHeadData⟩,b⟩

namespace Spec
open Checker
noncomputable section
variable (T : Spec)

def task : Task where
  rules := Bare.ax Numeric.sentence :: T.list
  zero := Test.zero
  next := Test.succ
  fail := Test.fail
  typed p e := by
    rcases List.mem_cons.mp e with rfl|h
    · exact Bare.ax_pure _
    exact T.pure _ h
  initial := Test.zero_pure
  step := Test.succ_pure
  last := Test.fail_pure

def check := Build.evaluator T.task.schema
def index := T.check.code

theorem quotient {e : ℕ} {B : ℕ → Prop}
    (u : ∀ r, T.task.schema.Local Raw.standardModel e r B) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (f : ℕ → U),
      Given T.task.schema Raw.standardModel V f e := by
  let C := T.task.schema
  let A : Lawful Raw.standardModel B := coherent (fun r => (u r).consistent)
  let f (i : ℕ) := A.name (numer Raw.standardModel i)
  refine ⟨A.U,A.rel,f,Schema.all_rules u A,?_,?_,?_⟩
  · exact (Schema.truth u A _ C.zero_in _ (fun _ _ => False)).mp (u 0).init
  · intro i
    have a := (Schema.truth u A _ C.step_in _ (fun _ _ => False)).mp (u i).advance
    unfold Test.step at a
    rw [A.mapped] at a
    exact a
  exact (Schema.truth u A _ C.fail_in _ (fun _ _ => False)).mp (u 0).failed

#print axioms quotient
end
end Spec
end GapStudy.GapNext.Iterate
