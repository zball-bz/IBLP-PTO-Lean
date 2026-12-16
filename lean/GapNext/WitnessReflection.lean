import GapNext.WitnessAnswers

/-! Uniform reflection into the set cut. The request and its certificate bounds range over all model numbers, while the checker and the finite basis stay fixed. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace SetCut
variable (C : SetCut V)


open Checker
variable {C}
theorem responds (R : Raw C.outside) {e : Num V}
    (h : Given task.schema R C.view C.digits e) (m : Num V) :
    ∃ B, Responses task.schema R e m B ∧ Checker.Prefix R m B := by
  obtain ⟨f,_,p⟩ := C.arbitrarily_long R task.schema m
  exact ⟨_,answer (C.arithmetic R) h p,C.coded R task.schema f m⟩

theorem reflects (T : Transfer standard C.outside (fun _ => False))
    (A : Raw C.inside) (e : Num C.rel) (h : C.inside Checker.index e e) :
    Induct (Reals C.rel) (Numeric.Edge A e) := by
  obtain ⟨i,rfl⟩ := C.nums.surjective e
  letI : Nonempty (Num V) := ⟨i⟩
  obtain ⟨R,_⟩ := (Bare.Reglue.arithmetic C.head).pa
  by_contra u
  have a := given R A (internal_truth T) i u
  exact Checker.sound T R i ((C.reads _ _ _).mp h) (responds R a)

#print axioms responds
#print axioms reflects
end SetCut
end GapStudy.GapNext.Ceiling
