import KPLevels.Axioms
import OneYTruth.BareGap.Spectrum

/-! The only extra relation symbols used by the upstream WO
formula are tags. Give them explicit definitions, naming the
number object, the first uncountable ordinal and the actual
level at that ordinal. No axioms of the head are postulated. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula

namespace Schema
variable {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def natural : Formula :=
  .and (inductiveSet 3)
    (.all 4 (.imp (inductiveSet 4) (.all 5 (.imp (bel 5 3) (bel 5 4)))))

def countable (j : ℕ) : Formula := alt (Index.zero j) (.ex 6 (surj 6 3 j))

def initial : Formula :=
  .and (Index.ordinal 0) (.and (.neg (countable 0))
    (.all 4 (.imp (bel 4 0) (countable 4))))

def assign : Formula :=
  .all 4 (.all 5 (.and (iffF (.rel 1 4 5) (bel 4 3))
    (.and (iffF (.rel 3 4 5) (.eq 4 2))
      (.and (iffF (.rel 5 4 5) (.eq 4 0))
        (.and (iffF (.rel 7 4 5) (.eq 4 3)) (iffF (.rel 9 4 5) (bel 4 2)))))))

def marker : Formula := .ex 0 (.ex 1 (.ex 2 (.ex 3
  (.and assign (.and natural (.and initial (Levels.history Truth.checks)))))))

def Tagged (V : Relation U) (w a z : U) := ∀x y,
  (V 1 x y ↔ Mem V x w) ∧ (V 3 x y ↔ x=z) ∧ (V 5 x y ↔ x=a) ∧
  (V 7 x y ↔ x=w) ∧ (V 9 x y ↔ Mem V x z)

theorem natural_real : natural.Real V D σ ζ ↔ Head.Omega V (σ 3) := by
  simp (disch:=decide) only [natural,Head.Omega,Real,real_all,real_imp,Head.inductive_real,
    bel,Mem,update_self,update_of_ne]

theorem countable_real {j : ℕ} (e : j≠6) :
    (countable j).Real V D σ ζ ↔ Small V (σ j) (σ 3) := by
  simp (disch:=first | exact e | decide) only [countable,Small,real_alt,Index.zero_real,
    Real,surj_real,update_self,update_of_ne]
  rfl

theorem initial_real : initial.Real V D σ ζ ↔ LeastUncountable V (σ 0) (σ 3) := by
  simp (disch:=decide) only [initial,LeastUncountable,Index.ordinal_real,countable_real,
    Real,real_all,real_imp,bel,Mem,update_self,update_of_ne]

theorem assign_real : assign.Real V D σ ζ ↔ Tagged V (σ 3) (σ 0) (σ 2) := by
  simp (disch:=decide) only [assign,Tagged,Real,real_all,real_iffF,bel,Mem,update_self,update_of_ne]

theorem marker_real : marker.Real V D σ ζ ↔
    ∃ a g z w, Tagged V w a z ∧ Head.Omega V w ∧ LeastUncountable V a w ∧
      Levels.History.Runs V a g z := by
  simp (disch:=decide) only [marker,Real,assign_real,natural_real,initial_real,
    Levels.history_real (Truth.checked V),update_self,update_of_ne,Levels.History.Runs]

theorem marker_first : marker.firstOrder := by
  have f (j) : (countable j).firstOrder := by
    simp [countable,Index.zero,alt,firstOrder,bel,Formula.all,surj_first]
  simp [marker,assign,natural,initial,inductiveSet,bounded,iffF,alt,firstOrder,Formula.all,
    Formula.imp,bel,Index.ordinal_first,f,Levels.history_first]

theorem Tagged.self (V : Relation U) (w a z : U) : Tagged (nameHead V w a z) w a z :=
  fun _ _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem Tagged.reduces (h : Tagged V w a z) : V=nameHead V w a z := by
  funext k x y
  match k with
  | 1 => exact propext (h _ _).1
  | 3 => exact propext (h _ _).2.1
  | 5 => exact propext (h _ _).2.2.1
  | 7 => exact propext (h _ _).2.2.2.1
  | 9 => exact propext (h _ _).2.2.2.2
  | 0 | 2 | 4 | 6 | 8 | _+10 => rfl

#print axioms marker_real
#print axioms Tagged.reduces
end Schema
end
end GapStudy.Separation
