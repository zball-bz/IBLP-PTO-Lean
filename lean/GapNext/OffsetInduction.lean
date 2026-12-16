import GapNext.OffsetNeed

/-! Induction on internally bounded assertions over the common number sort. These predicates are actual reals of the ambient structure, so ordinary set induction is sufficient. -/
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


open Checker
variable (R : Raw C.outside)

theorem arithmetic (R : Raw C.outside) : Arithmetic R := by
  letI : Nonempty (Num V) := ⟨R.zero⟩
  exact Checker.arithmetic (Bare.Reglue.arithmetic C.head) R

theorem successor_case (R : Raw C.outside) (i j : Num V) :
    C.outside lessIndex j (R.S i) ↔ C.outside lessIndex j i ∨ j=i := by
  have A := C.arithmetic R
  constructor
  · intro k
    by_cases p : C.outside lessIndex j i
    · exact .inl p
    exact .inr (A.ord.trichotomous _ _ p (fun l => (A.succ i j).mpr l k))
  rintro (p|rfl)
  · exact A.ord.trans _ _ _ p (A.lt_step i)
  exact A.lt_step j

include C in
theorem real {P : Num V → Prop} (d : Def V {BoundedDef.nat} P) :
    Reals V P := by
  obtain ⟨y,h,m⟩ := d.separate C.head C.head.omega (fun i => (C.head.numbers _).mp i.property)
  exact ⟨y,fun _ q => (C.head.numbers _).mpr (h _ q),funext fun i => propext (m i)⟩

theorem induction {P : Num V → Prop} (d : Def V {BoundedDef.nat} P) (z : P R.zero)
    (s : ∀ i, P i → P (R.S i)) : ∀ n, P n := by
  letI : Nonempty (Num V) := ⟨R.zero⟩
  have A := C.arithmetic R
  have m := Bare.Reglue.arithmetic C.head
  apply m.ti_with (C.real d) _ (Definable.predicate _ _)
  intro i h
  rcases A.prior i with rfl|⟨j,rfl⟩
  · exact z
  exact s _ (h j (A.lt_step _))

def Before (f : C.Obj) (i : Num V) :=
  ∀ j y, C.Row f j y → C.outside lessIndex j i

def Segment (S : Schema) (f : C.Obj) (i : Num V) :=
  C.Before f i ∧ Enough S R C.view C.digits (C.lookup f) i

theorem before_def {f' : X → C.Obj} {i' : X → Num V}
    (f : Term Γ (fun x => (f' x).val)) (i : Term Γ (fun x => (i' x).val)) :
    Def V Γ (fun v => C.Before (f' v) (i' v)) := by
  refine C.every ?_
  intro Y Δ π m j u
  refine C.all_obj ?_
  intro Z Θ ρ t y v
  exact (C.row_def ((m.trans t).term f) (t.term u) v).imp
    (Joint.tests C.head lessIndex (t.term u) ((m.trans t).term i))

theorem available (S : Schema) :
    Def V {BoundedDef.nat} (fun i => ∃ f, C.Segment R S f i) := by
  refine C.ex ?_
  intro Y Δ π m y v
  have i : Term Δ (fun x => (π x).val) := m.term (by exact .inl rfl)
  exact (C.before_def v i).and (C.enough S R v i)

#print axioms induction
end Port
end GapStudy.GapNext.Offset
