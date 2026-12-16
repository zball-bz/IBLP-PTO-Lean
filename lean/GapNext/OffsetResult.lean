import GapNext.OffsetMoment

/-! The open supply is strictly stronger than the single omega-offset horizon in every finite block. -/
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


theorem once_spec (n : ℕ) : Fragment.theory [chartOnce n]=once n := by
  ext φ
  simp [Fragment.theory,once]

theorem pure_chart (n : ℕ) : ∀ p∈[chartOnce n], Formula.firstOrder p := by
  intro p h
  exact once_pure (n:=n) (.inr (List.mem_singleton.mp h))

theorem program (n : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ proves (loose n) (Declared.ofFull P) ∧
      ¬proves (once n) (Declared.ofFull P) ∧ pto (once n)<(Declared.ofFull P).otp := by
  rw [←once_spec]
  exact Fragment.separates (pure_chart n) (single n)

theorem strict (n : ℕ) : pto (once n)<pto (loose n) := by
  rw [←once_spec]
  exact Fragment.strict (pure_chart n) (single n)

theorem bounds (n : ℕ) : seedRank (n+2)<pto (once n) ∧
    pto (once n)<pto (loose n) ∧ pto (loose n)<seedRank (n+3) :=
  ⟨above_seed n,strict n,Iterate.strict n⟩

theorem initial : seedRank 2<pto (once 0) ∧
    pto (once 0)<Fragments.size ThreeSort.Arithmetic.convention Weak.W ∧
    Fragments.size ThreeSort.Arithmetic.convention Weak.W < seedRank 3 :=
  ⟨above_seed 0,(strict 0).trans_eq Weak.exact_pto.symm,Ceiling.weak_strict⟩

#print axioms program
#print axioms bounds
#print axioms initial
end GapStudy.GapNext.Offset
