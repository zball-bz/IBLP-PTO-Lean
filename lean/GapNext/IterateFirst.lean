import GapNext.CeilingSame
import GapNext.ShutterTower

/-! The standard auxiliary domain has all subsets of the ordinary natural numbers and the countable ordinals. Countable bounding needs no assumption on the continuum. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Ordinary
open Aux Aux.Joint
variable {r : ℕ}
open Ordinal
open scoped Ordinal
noncomputable section

abbrev Ord := (ω_ 1 : Ordinal.{0}).ToType
abbrev Real := ℕ → Prop

instance ordinary_nonempty : Nonempty Ord :=
  ⟨ToType.mk ⟨0,omega0_pos.trans omega0_lt_omega_one⟩⟩

theorem bounded (g : ℕ → Ord) : ∃ b, ∀ n, g n < b := by
  let d := fun n => (ToType.mk.symm (g n)).val
  have q : ∀ n, d n < ω_ 1 := fun n => (ToType.mk.symm (g n)).property
  have l := Cardinal.isSuccLimit_omega 1
  have v := iSup_lt_omega_one (f:=fun n => Order.succ (d n)) fun n => l.succ_lt (q n)
  refine ⟨ToType.mk ⟨_,v⟩,fun n => ?_⟩
  rw [←ToType.mk.symm.lt_iff_lt,OrderIso.symm_apply_apply]
  exact Order.lt_succ (d n) |>.trans_le
    (Ordinal.le_iSup (fun n => Order.succ (d n)) n)

theorem later (a : Ord) : ∃ b, a<b := by
  obtain ⟨b,t⟩ := bounded fun _ => a
  exact ⟨_,t 0⟩

abbrev Cart := Args 3 ℕ Real Ord
abbrev Key (r : ℕ) := Fin r × Ord
abbrev Table (r : ℕ) := Key r → Cart → Prop

def model (Q : Table r) : Aux.Frame 0 r 3 ℕ Real Ord where
  eqN := Eq
  eqO := Eq
  lt := (· < ·)
  test := standard
  mem n X := X n
  rel i t := Q (i,t 0)

theorem reports (Q : Table r) (x : ℕ → Prop) : (model Q).sets x := ⟨x,rfl⟩

#print axioms bounded
end
end Ordinary
end GapStudy.GapNext.Iterate
