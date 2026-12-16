import GapNext.InteriorAdvance

/-! Strict cofinal approximations to every open ordinal by the single clock plus finitely many WO sentences. The union recovers the original WO consequences one program at a time. -/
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

namespace Flight

noncomputable section

def ladder (d : ℕ) : ℕ → Stage d := Nat.rec (start d) (fun i L => L.step i)

theorem increasing (d : ℕ) : StrictMono fun i => (ladder d i).rank :=
  strictMono_nat_of_lt_succ fun i => (ladder d i).strict i

theorem starts (d : ℕ) : (ladder d 0).language=once d := once_spec d

theorem contains (d : ℕ) : Monotone fun i => (ladder d i).language :=
  monotone_nat_of_le_succ fun i => (ladder d i).extends_language i

theorem captures (d : ℕ) (Q : Declared.Order) :
    proves (loose d) Q ↔ ∃ i, proves (ladder d i).language Q :=
  ⟨fun p => ⟨Stage.code Q+1,(ladder d _).include_code Q p⟩,
    fun ⟨i,p⟩ => (ladder d i).sound p⟩

theorem joint (d : ℕ) : (⨆ i, (ladder d i).rank)=pto (loose d) := by
  refine le_antisymm (Ordinal.iSup_le_iff.mpr fun i => (ladder d i).below.le) ?_
  apply pto_le
  intro Q h
  obtain ⟨i,p⟩ := (captures _ _).mp h
  exact (otp_le p).trans (Ordinal.le_iSup (fun i => (ladder d i).rank) i)

theorem holds_weak (Q : Declared.Order) :
    ThreeSort.Arithmetic.derives Weak.W Q ↔ ∃ i, proves (ladder 0 i).language Q :=
  (show ThreeSort.Arithmetic.derives Weak.W Q ↔ proves (loose 0) Q from
    ⟨Weak.to_open Q,Weak.from_open Q⟩).trans (captures _ _)

theorem weak_sum : (⨆ i, (ladder 0 i).rank)=Fragments.size ThreeSort.Arithmetic.convention Weak.W :=
  (joint 0).trans Weak.exact_pto.symm

#print axioms increasing
#print axioms starts
#print axioms joint
#print axioms weak_sum
end
end Flight
end GapStudy.GapNext.Offset
