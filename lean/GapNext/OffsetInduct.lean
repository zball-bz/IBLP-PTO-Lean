import GapNext.OffsetReflect

/-! A port supports both the ordinary induction check and the internal proof of the universal order when the specification is reliable. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Port
variable (C : Port V)
variable {C} (T : Spec)
open Spec
theorem pull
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
  have z := Port.reflects T A b R (ν e) ((f _ _ _).mpr p)
  rw [Spec.digits R ν f] at z
  obtain ⟨X,g⟩ := t.existsSet
  have w := (Numeric.accurate.2 R _ _ _).mp
    (number_valid (internal_truth A) Numeric.true_sentence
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

theorem universal (e : Reliable T)
    (b : Tables.Satisfies C.view T.list) (A : Transfer standard C.outside (fun _ => False)) :
    Bare.Holds C.head (Declared.ofFull (T.witness e)) := by
  letI : Nonempty (Num C.rel) :=
    ⟨⟨_,(C.core.numbers _).mpr C.core.least.1.1.choose_spec.1⟩⟩
  have l := internal_truth A
  have m := model A
  have d : IsStrictTotalOrder ℕ (standard (indexOf T.program)) := by
    rw [T.program_iff Universal.S]
    exact T.strict _
  have t := T.controls m (fun R i p => Port.reflects T A b R i p)
  apply C.back
  refine ⟨linearSubset l d (Descent.inside C.inside none),?_⟩
  intro P h q x _
  exact t P h (fun i ih => q i trivial (fun j _ b => ih j b)) x


#print axioms universal
end Port
end GapStudy.GapNext.Offset
