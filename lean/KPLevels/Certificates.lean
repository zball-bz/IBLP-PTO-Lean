import KPLevels.Closure
import OneYTruth.Gap.HistoryScan
import KPSep.First

/-! The quantifier-free parameters for a localized history
are kept separate from its carrier, at slot 13. The formula
itself is the supplied history test, relativized to that carrier. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}
open Parse

def inputs (p i g x : U) (j : ℕ) := if j=0 then i else if j=8 then g else if j=13 then p else x

def TestRuns (V : Relation U) (p i g x : U) :=
  EdgeCode.Sat V (HeadTest.form (Levels.history Truth.checks)) (inputs p i g x)

theorem check_TestRuns (p0 : Term Γ f) (i0 : Term Γ g) (g0 : Term Γ h) (x0 : Term Γ i) :
    Def V Γ (fun z => TestRuns V (f z) (g z) (h z) (i z)) := by
  refine ⟨_,HeadTest.small (Levels.history Truth.checks),
    fun j z => inputs (f z) (g z) (h z) (i z) j,?_,fun _ => Iff.rfl⟩
  intro j
  by_cases a : j=0
  · subst j;exact i0
  by_cases b : j=8
  · subst j; exact g0
  by_cases c : j=13
  · subst j; exact p0
  simp only [inputs,a,b,c,if_false];exact x0

theorem localized (i g x : Inside V p) :
    TestRuns V p i.val g.val x.val ↔ Levels.History.Runs (inner V p) i g x := by
  let σ := fun j : ℕ => if j=0 then i else if j=1 then g else x
  have fits (j : ℕ) : inputs p i.val g.val x.val (HeadTest.slot j)=(σ j).val := by
    by_cases a : j=0
    · subst j;rfl
    by_cases b : j=1
    · subst j;rfl
    simp (disch:=omega) [inputs,HeadTest.slot,σ,a,b]
  exact (Levels.History.form_inner (σ:=σ) (τ:=inputs p i.val g.val x.val)
    (Levels.Syntax.history_matrix Truth.checks) rfl fits).trans
      (Levels.history_real (σ:=σ) (Truth.checked (inner V p)))

def RealLevel (V : Relation U) (i b : U) := ∃ g, Levels.History.Runs V i g b

namespace Core
variable (H : Core V) [Nonempty U]
include H

theorem run_iff (i g x : U) : Levels.History.Runs V i g x ↔
    ∃ p, SafeHull V p ∧ Mem V H.omega p ∧ Mem V i p ∧ Mem V g p ∧ Mem V x p ∧ TestRuns V p i g x := by
  constructor
  · intro h
    obtain ⟨p,r,w,d,e,k⟩ := H.ready i g x
    exact ⟨p,r,w,d,e,k,(localized ⟨i,d⟩ ⟨g,e⟩ ⟨x,k⟩).mpr
      ((H.history w r _ _ _).mpr h)⟩
  rintro ⟨p,r,w,d,e,k,c⟩
  exact (H.history w r ⟨i,d⟩ ⟨g,e⟩ ⟨x,k⟩).mp ((localized _ _ _).mp c)

theorem read_history (f0 : Term Γ f) (g0 : Term Γ g) (h0 : Term Γ h) :
    E1 V Γ (fun z => Levels.History.Runs V (f z) (g z) (h z)) := by
  have d : Def V (up Γ id) (fun z => SafeHull V z.2 ∧ Mem V H.omega z.2 ∧
      Mem V (f z.1) z.2 ∧ Mem V (g z.1) z.2 ∧ Mem V (h z.1) z.2 ∧
      TestRuns V z.2 (f z.1) (g z.1) (h z.1)) := by kp_form
  exact (E1.some d).congr fun z => (H.run_iff _ _ _).symm

theorem real_level : Binary V (RealLevel V) :=
  E1.exists' H.kp (H.read_history ((ident.fst id).fst id) (.snd _ _) ((Term.snd _ id).fst id))

end Core

theorem covers_level (l : Constructible Truth.checks V) (x : U) :
    ∃ i g b, Levels.History.Runs V i g b ∧ Mem V x b := by
  obtain ⟨i,g,b,h,m⟩ := l x
  let σ := fun j : ℕ => if j=0 then i else if j=1 then g else b
  exact ⟨i,g,b,(Levels.history_real (σ:=σ) (D:=fun _ => True) (ζ:=fun _ _ => False)
    (Truth.checked V)).mp ((Levels.history_iff (σ:=σ) Truth.checks).mpr h),m⟩

#print axioms Core.read_history
#print axioms Core.real_level
#print axioms covers_level
end
end GapStudy.Separation
