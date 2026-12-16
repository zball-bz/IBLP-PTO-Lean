import GapNext.IterateResult

/-! Exact finite bases in the unchanged set language and two strict inequalities around every open segment. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling


def finite (n : ℕ) : Set Formula := {φ | φ∈Outer.list n}

theorem sentences (n : ℕ) (p : Formula) :
    Derives (Readback.thin ∅) (finite n) p ↔
      Derives (Readback.thin ∅) (segment (n+1)) p :=
  ⟨Bare.Reglue.transfer (fun _ h => Outer.pure h) (fun _ h => segment_pure h)
    (fun h => Outer.exact.mpr h),
   Bare.Reglue.transfer (fun _ h => segment_pure h) (fun _ h => Outer.pure h)
    (fun h => Outer.exact.mp h)⟩

theorem basis (n : ℕ) :
    ∃ L : List Formula, (∀ p∈L, p.firstOrder) ∧
      (∀ {X : Type} [Nonempty X] {V : ℕ → X → X → Prop},
        Tables.Satisfies V L ↔ ∀ p∈segment n, Valid V (fun _ => True) p) ∧
      ∀ Q : Declared.Order, proves {p | p∈L} Q ↔ proves (loose n) Q := by
  cases n with
  | zero =>
    refine ⟨Tables.finiteBase,fun _ h => Tables.pure h,?_,?_⟩
    · intro X _ V
      exact Tables.exact.trans RealGap.same_models
    intro Q
    exact (basis_wo Q).trans ⟨Weak.to_open Q,Weak.from_open Q⟩
  | succ n =>
    exact ⟨Outer.list n,fun _ h => Outer.pure h,Outer.exact,
      fun Q => (sentences n _).trans (exact_segment _ Q)⟩

theorem window (k : ℕ) :
    seedRank (k+2)<pto (loose k) ∧ pto (loose k)<seedRank (k+3) :=
  ⟨(strict_open k).1,strict k⟩

theorem labels (k : ℕ) :
    (seedWord (k+2)).val.values=[1,k+3] ∧
    rho (seedWord (k+2))<pto (loose k) ∧ pto (loose k)<rho (seedWord (k+3)) ∧
    (seedWord (k+3)).val.values=[1,k+4] :=
  ⟨rfl,(window k).1,(window k).2,rfl⟩

#print axioms basis
#print axioms labels
end GapStudy.GapNext.Iterate
