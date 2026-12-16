import KPLevels.Theory
import OneYTruth.BareGap.Exact
import StrongUpper.Upper

/-! The conservative tagging convention gives the very same WO
sentence as the finite-block calibration, including the declared
recursive domain. This comparison does not use additional
separation on omega. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration

namespace Schema

theorem proof {T : Set Formula} (h : ∀p ∈ T, Formula.firstOrder p) {p : Formula}
    (f : p.firstOrder) : Derives (Readback.thin ∅) T p ↔
      ∀ {U : Type} [Nonempty U] (V : Relation U), Models V T → Valid V (fun _ => True) p := by
  constructor
  · intro u _ _ V v
    exact sound u (fun _ e => (Set.notMem_empty _ e).elim) v
  intro u
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D non _ a
  apply (Defined.pure_valid non f).mpr
  exact u W fun p k => (Defined.pure_valid non (h p k)).mp (a _ k)

theorem conservative {p : Formula} (m : Matrix false p) :
    Derives (Readback.thin ∅) Marked p ↔ Derives (Readback.thin ∅) KL p := by
  rw [proof (fun _ e => marked_first e) m.first,proof (fun _ e => kl_first e) m.first]
  constructor
  · intro h U _ V e σ ζ _
    obtain ⟨W,l,v⟩ := expand e
    exact (pure_same l m σ ζ ζ _ _).mpr (h W v σ ζ (fun _ => trivial))
  intro h U _ V e
  exact h V (forget e)

variable {Q : Declared.Order}

theorem from_block {k : ℕ} (h : Bare.proves (Bare.plus (k+1)) Q) : Bare.proves Marked Q := by
  apply (Bare.proof_iff (fun _ e => marked_first e) _).mpr
  intro U _ V e
  exact (Bare.proof_iff (fun _ e => Bare.plus_pure e) _).mp h V (blocks e k)

theorem from_clock (h : ThreeSort.Arithmetic.derives GapNext.Strong.S Q) :
    Bare.proves Marked Q := by
  obtain ⟨_,e⟩ := GapNext.StrongUpper.finite_block h
  exact from_block e

theorem one_y_lower : OneY.PairPTO.alpha ≤ Bare.pto Marked := by
  rw [←Bare.finite_sup.2]
  exact ciSup_le fun _ => Bare.pto_le fun _ p => Bare.otp_le (from_block p)

#print axioms conservative
#print axioms from_block
#print axioms from_clock
#print axioms one_y_lower
end Schema
end
end GapStudy.Separation
