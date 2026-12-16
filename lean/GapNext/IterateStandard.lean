import GapNext.IterateValidate

/-! Agreement at each standard numeral and the actual ordinary placement give standard well-foundedness without any assumption on the programs accepted by the checker. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Spec
open Checker
noncomputable section
variable (T : Spec)

theorem digits {N : Type} {W : ℕ → N → N → Prop} (R : Raw W)
    (ν : ℕ ≃ N) (f : ∀ i x y, W i (ν x) (ν y) ↔ standard i x y) (e : ℕ) :
    ν e=Numeric.num R e := by
  induction e with
  | zero =>
    exact (R.zero_graph _ _).mp ((f _ 0 _).mpr
      ((Raw.standardModel.zero_graph 0 _).mpr rfl))
  | succ e ih =>
    rw [Numeric.num_succ,←ih]
    exact (R.succ_graph _ _).mp ((f _ _ _).mpr
      ((Raw.standardModel.succ_graph e _).mpr rfl))

theorem pull {blocks : ℕ} {C : SetCut V blocks}
    (P : RankTransfer.Placement C.head standard
      (ThreeSort.Arithmetic.Reals ThreeSort.Arithmetic.ordinary))
    (b : Tables.Satisfies C.view T.list)
    (e : ℕ) (p : standard T.index e e) :
    Induct (ThreeSort.Arithmetic.Reals ThreeSort.Arithmetic.ordinary)
      (Descent.restrict standard (some e.unpair.1) e.unpair.2) := by
  letI : Nonempty (Num V) := ⟨P.e 0⟩
  letI : Nonempty (Num C.rel) := ⟨C.nums (P.e 0)⟩
  let ν := P.e.trans C.nums
  have f (i x y) : C.inside i (ν x) (ν y) ↔ standard i x y :=
    (C.reads i _ _).trans (P.agree i x y)
  have A : Transfer standard C.outside (fun _ => False) := Standard.true_arithmetic P.e P.agree
  have t := Bare.Reglue.arithmetic C.core
  obtain ⟨R,_⟩ := t.pa
  have z := T.reflects A b R (ν e) ((f _ _ _).mpr p)
  rw [digits R ν f] at z
  obtain ⟨X,g⟩ := t.existsSet
  have w := (Numeric.accurate.2 R _ _ _).mp
    (number_valid (SetCut.internal_truth A) Numeric.true_sentence
      (fun _ => R.zero) (fun _ => X) (fun _ => g))
  have r : Numeric.Edge R (Numeric.num R e) =
      Descent.restrict C.inside (some e.unpair.1) e.unpair.2 := by
    have j := (Numeric.good t R).paired e.unpair.1 e.unpair.2
    rw [Nat.pair_unpair] at j
    funext x y
    apply propext
    rw [Numeric.Edge,←j,R.left_pair,R.right_pair,Numeric.read_fixed t w,Numeric.read_fixed t w,
      Numeric.read_fixed t w]
    rfl
  rw [r] at z
  exact Standard.lift P ((Descent.restrict_iff (Bare.Reglue.arithmetic C.head) _ _).mp
    (Standard.lift C.placement ((Descent.restrict_iff t _ _).mp z)))

#print axioms pull
end
end Spec
end GapStudy.GapNext.Iterate
