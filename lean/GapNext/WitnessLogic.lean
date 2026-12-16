import GapNext.NumericTarget

/-! A fixed language for countermodels with a variable program index. A designated element and a successor chain recover the standard integer requests. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Test
variable {σ : ℕ → U} {ζ : ℕ → U → Prop}

noncomputable section
def fixed : List Formula := Bare.ax Numeric.sentence :: Tables.finiteBase
def zero : Formula := .and (number 0) (Eliminate.test (BareRun.formula Raw.zeroIndex) 0 0)
def succ : Formula := .and (number 1) (Eliminate.test (BareRun.formula Raw.succIndex) 0 1)
def fail : Formula := Eliminate.translate (Reduct.body Numeric.challenge)

theorem fixed_pure (p : Formula) (l : p∈fixed) : p.firstOrder := by
  rcases List.mem_cons.mp l with rfl|h
  · exact Bare.ax_pure _
  exact Tables.pure h

theorem zero_pure : zero.firstOrder := ⟨trivial,Eliminate.test_first _ _ _⟩
theorem succ_pure : succ.firstOrder := ⟨trivial,Eliminate.test_first _ _ _⟩
theorem fail_pure : fail.firstOrder := Eliminate.first (body_pure _)

def At (V : ℕ → U → U → Prop) (p : Formula) (σ : ℕ → U) :=
  p.Real V (fun _ => True) σ (fun _ _ => False)

def step (x y : U) := update (fun _ : ℕ => x) 1 y

theorem eval_test (H : HeadData V) (t i j : ℕ)
    (x y : Num V) (a : σ i=x.val) (b : σ j=y.val) :
    At V (Eliminate.test (BareRun.formula t) i j) σ ↔ Eliminate.relation H t x y := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨K,g⟩ := Bare.named H
  rw [At,TestExtension.real (TestExtension.agrees H) (Eliminate.test_original _ _ _),
    Eliminate.test_real g,a,b,←Eliminate.tests_eq]
  rfl

theorem at_zero (H : HeadData V) (R : Raw (Eliminate.relation H)) :
    At V zero (fun _ => x) ↔ x=R.zero.val := by
  constructor
  · rintro ⟨n,p⟩
    exact congrArg Subtype.val ((R.zero_graph _ _).mp
      ((eval_test (σ:=fun _ => x) H _ _ _ ⟨x,n⟩ ⟨x,n⟩ rfl rfl).mp p))
  rintro rfl
  exact ⟨R.zero.property,(eval_test (σ:=fun _ => R.zero.val) H _ _ _ R.zero R.zero rfl rfl).mpr
    ((R.zero_graph _ _).mpr rfl)⟩

theorem at_succ (H : HeadData V) (R : Raw (Eliminate.relation H)) (x : Num V) :
    At V succ (step x.val y) ↔ y=(R.S x).val := by
  have a : step x.val y 0=x.val := by simp [step]
  have b : step x.val y 1=y := by simp [step]
  constructor
  · rintro ⟨n,p⟩
    have t : NatObj V y := b ▸ (show NatObj V (step x.val y 1) from n)
    exact congrArg Subtype.val ((R.succ_graph _ _).mp ((eval_test H _ _ _ x ⟨y,t⟩ a b).mp p))
  rintro rfl
  exact ⟨by change NatObj V _;rw [b];exact (R.S x).property,
    (eval_test H _ _ _ x (R.S x) a b).mpr ((R.succ_graph _ _).mpr rfl)⟩

theorem at_fail (H : HeadData V) (R : Raw (Eliminate.relation H)) (x : Num V) :
    At V fail (fun _ => x.val) ↔ ¬Induct (Reals V) (Numeric.Edge R x) := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨K,g⟩ := Bare.named H
  have a : Reduct.Agrees (TestExtension.extend H) (Reduct.width Numeric.challenge)
      (fun _ => x.val) (fun _ => (show Num (TestExtension.extend H) from x))
      (fun _ => Reduct.read V x.val) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  rw [At,fail,TestExtension.real (TestExtension.agrees H) (Eliminate.original _),
    Eliminate.real g,Reduct.correctness _ a,Eliminate.tests_eq]
  exact Numeric.answer R

#print axioms at_fail
end
end Test
end GapStudy.GapNext.Ceiling
