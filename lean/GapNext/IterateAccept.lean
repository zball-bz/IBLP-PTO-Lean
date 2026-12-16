import GapNext.IterateStandard

/-! The ordinary interpretation supplies the soundness test for every finite number of blocks. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling


def Reliable (T : Spec) :=
  ∀ e, standard T.index e e → WellFounded (Numeric.Edge Raw.standardModel e)

theorem reliable (n : ℕ) : Reliable (standardCut n) := by
  obtain ⟨U,V,M,h,⟨P⟩⟩ := Ordinary.placed (n+1)
  obtain ⟨C,l⟩ := set_cut_at M h
  subst M
  intro e q
  have t := (standardCut n).pull (C:=C) P (Outer.rules C.toChain) e q
  let r := Numeric.Edge Raw.standardModel e
  have a := t (Acc r) (ThreeSort.Arithmetic.all_reals _)
    (fun x ih => .intro x (fun y b => ih y ((Standard.decode _ _ _).mp b)))
  exact ⟨a⟩

#print axioms reliable
end GapStudy.GapNext.Iterate
