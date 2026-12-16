import GapNext.OffsetPosition

/-! Number names and arithmetic truth respect an arbitrary transitive port. -/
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
variable {C}

theorem zero_map (R : Raw C.outside) (A : Raw C.inside) : C.nums R.zero=A.zero :=
  (A.zero_graph _ _).mp ((C.reads _ _ _).mpr ((R.zero_graph R.zero _).mpr rfl))

theorem step_map (R : Raw C.outside) (A : Raw C.inside) (i : Num V) :
    C.nums (R.S i)=A.S (C.nums i) :=
  (A.succ_graph _ _).mp ((C.reads _ _ _).mpr ((R.succ_graph _ _).mpr rfl))

def digits (C : Port V) (i : Num V) : C.Obj := (C.nums i).val

theorem read_arithmetic (C : Port V) (φ : Fml) (h : φ.Pure) (σ : ℕ → Num V) :
    φ.Real C.inside (fun _ => False) (C.nums ∘ σ) ↔ φ.Real C.outside (fun _ => False) σ := by
  induction φ generalizing σ with
  | eq => exact C.nums.injective.eq_iff
  | rel => exact C.reads _ _ _
  | pred => exact h.elim
  | neg _ ih => exact not_congr (ih h _)
  | and _ _ ih jh => exact and_congr (ih h.1 _) (jh h.2 _)
  | ex i p ih =>
    rw [Fml.Real,Fml.Real,←C.nums.exists_congr_right]
    refine exists_congr fun y => ?_
    rw [←ih h]
    have e : C.nums ∘ update σ i y=update (C.nums ∘ σ) i (C.nums y) :=
      Checker.compose _ _ _ _
    rw [e]

theorem internal_truth (T : Transfer standard C.outside (fun _ => False)) :
    Transfer standard C.inside (fun _ => False) := by
  refine ⟨T.names,?_⟩
  intro φ h p σ
  have w := (C.read_arithmetic φ h (C.nums.symm ∘ σ)).mpr (T.truth φ h p _)
  rwa [←Function.comp_assoc,Equiv.self_comp_symm,id_comp] at w

theorem model (T : Transfer standard C.outside (fun _ => False)) :
    ModelOf numberTruth C.inside (Reals C.rel) := by
  have d := Bare.Reglue.arithmetic C.core
  refine ⟨d.existsSet,?_⟩
  intro p h
  cases h with
  | number h => exact number_valid (internal_truth T) h
  | induction => exact d.base _ .induction
  | comp a b => exact d.base _ (.comp a b)


#print axioms internal_truth
end Port
end GapStudy.GapNext.Offset
