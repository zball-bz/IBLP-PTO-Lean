import KPLevels.KNamed
import KPLevels.Lower

/-! Same-program conservativity on recursive WO statements,
without V=L or a postulated head in K. The first uncountable
of L may be countable in the ambient model. -/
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

theorem name_conservative {p : Formula} (m : Matrix false p) :
    Derives (Readback.thin ∅) KNamed p ↔ Derives (Readback.thin ∅) K p := by
  rw [proof (fun _ e => named_first e) m.first,proof (fun _ e => k_first e) m.first]
  constructor
  · intro h U _ V e σ ζ _
    obtain ⟨W,l,v⟩ := name_K e
    exact (pure_same l m σ ζ ζ _ _).mpr (h W v σ ζ (fun _ => trivial))
  intro h U _ V e
  exact h V (forget_K e)

theorem same_wo (Q : Declared.Order) : Bare.proves KNamed Q ↔ Bare.proves Marked Q := by
  constructor
  · intro h
    apply (Bare.proof_iff (fun _ e => marked_first e) Q).mpr
    intro U _ V m
    exact (Bare.proof_iff (fun _ e => named_first e) Q).mp h V (marked_named m)
  intro h
  apply (Bare.proof_iff (fun _ e => named_first e) Q).mpr
  intro U _ V m
  obtain ⟨B,t⟩ := head_of_named m
  rw [t]
  exact B.proof Q h

theorem same_size : Bare.pto KNamed = Bare.pto Marked := by
  exact congrArg sSup (show Bare.types KNamed=Bare.types Marked from
    Set.ext fun _ => exists_congr fun Q => and_congr (same_wo Q) Iff.rfl)

theorem global_to_K {k : ℕ} {Q : Declared.Order} (h : Bare.proves (Bare.plus (k+1)) Q) :
    Bare.proves KNamed Q := (same_wo _).mpr (from_block h)

theorem clock_to_K {Q : Declared.Order}
    (h : ThreeSort.Arithmetic.derives GapNext.Strong.S Q) :
    Bare.proves KNamed Q := (same_wo _).mpr (from_clock h)

theorem K_lower : OneY.PairPTO.alpha ≤ Bare.pto KNamed :=
  same_size.symm ▸ one_y_lower

#print axioms name_conservative
#print axioms same_wo
#print axioms same_size
#print axioms clock_to_K
#print axioms K_lower
end Schema
end
end GapStudy.Separation
