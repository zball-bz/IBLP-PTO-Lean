import Carry.BareAssembly
import OneYTruth.BareGap

/-! A strengthening of the ordinal comparison. For fixed positive n
the two bare theories have exactly the same models and consequences
in the published calculus. The ordinal computation is a separate input. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open OneY.PairPTO OneY.PairPTO.Calibration
variable {n : ℕ}

theorem models [Nonempty U] (hn : 0<n) :
    (∀ p ∈ minus n, Valid V (fun _ => True) p) ↔
      (∀ p ∈ plus n, Valid V (fun _ => True) p) := by
  rw [minus_models,plus_models]
  exact exists_congr fun M => same M hn

theorem models_in [Nonempty U] (hn : 0<n) {D : (U → Prop) → Prop} (ne : ∃ X, D X) :
    (∀ p ∈ minus n, Valid V D p) ↔ (∀ p ∈ plus n, Valid V D p) := by
  have m : (∀ p ∈ minus n, Valid V D p) ↔ (∀ p ∈ minus n, Valid V (fun _ => True) p) :=
    forall_congr' fun _ => forall_congr' fun h => Defined.pure_valid ne (minus_pure h)
  have l : (∀ p ∈ plus n, Valid V D p) ↔ (∀ p ∈ plus n, Valid V (fun _ => True) p) :=
    forall_congr' fun _ => forall_congr' fun h => Defined.pure_valid ne (plus_pure h)
  exact m.trans ((models hn).trans l.symm)

theorem sentences (hn : 0<n) (φ : Formula) :
    Derives (Readback.thin ∅) (minus n) φ ↔ Derives (Readback.thin ∅) (plus n) φ := by
  constructor
  · intro d
    apply OneY.PairPTO.ACA.Second.complete
    intro U _ W D non b h
    exact sound d b ((models_in hn non).mpr h)
  intro d
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D non b h
  exact sound d b ((models_in hn non).mp h)

theorem programs (hn : 0<n) (Q : Declared.Order) :
    proves (minus n) Q ↔ proves (plus n) Q :=
  sentences hn _

theorem spectra (hn : 0<n) : types (minus n)=types (plus n) :=
  Set.ext fun _ => exists_congr fun Q => and_congr (programs hn Q) Iff.rfl

theorem same_pto (hn : 0<n) : pto (minus n)=pto (plus n) := by
  rw [pto,pto,spectra hn]

theorem integer (hn : 0<n) :
    (seedWord (n+1)).val.values=[1,n+2] ∧ types (minus n)=types (plus n) ∧
    pto (minus n)=OneY.PairPTO.rho (seedWord (n+1)) ∧ pto (plus n)=OneY.PairPTO.rho (seedWord (n+1)) := by
  have equal := same_pto hn
  have lower := local_lower hn
  have upper := pto_le (Γ:=plus n) fun _ d => (global_strict hn d).le
  have con := le_antisymm (equal.trans_le upper) lower
  exact ⟨rfl,spectra hn,con,equal.symm.trans con⟩

#print axioms models
#print axioms sentences
#print axioms programs
#print axioms spectra
#print axioms same_pto
#print axioms integer
end OmegaY.PTO.Gap.Thin.Bare.Reglue
