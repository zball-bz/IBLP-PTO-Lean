import KPLevels.Unfold

/-! The arbitrary real-domain clock is solved by the existing
partial-history recursion theorem in Π²₁-comprehension. -/
namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}
open Local
open OmegaY.PTO.Gap.SetTree (Term)
variable {B : Local.Ground M} {I E : M.F}

def recursion (e : Clock B I E) (p : Low) (ρ : ThreeSort.Env M) : Recursion B where
  domain i := M.upper i I
  prior i j := B.edge E i j
  step F i x := p.eval (input ρ i x (part B I E F i))
  dom_def := fun t => Simple.elem t (Term.const _)
  prev_def := fun t u => B.edge_def (Term.const _) t u
  step_def := fun t u v => part_eval B I E p ρ t u v
  dep := by
    intro F G i _ h x
    rw [part_unique B I E h]
  wf := e.2.2.2

theorem from_CA₁ (B : Local.Ground M) (a : LevelCA M 1) : Scheme B := by
  intro I E e p ρ
  obtain ⟨F,h⟩ := (recursion e p ρ).solve a
  exact ⟨F,fun i n => ⟨_,part_iff B I E F i,h i n⟩⟩

theorem to_CA₁ {Q : Declared.Order} (h : derives R Q) : derives (Tagged.T 1) Q := by
  apply (level_WO 1 Q).mpr
  intro M n a
  obtain ⟨B⟩ := Local.ground n a
  exact (real_wo _).mp h M B (from_CA₁ B a)

theorem bound_CA₁ : Fragments.size convention R ≤ Fragments.size convention (Tagged.T 1) :=
  Fragments.upper convention fun _ h => Fragments.instance_le convention (to_CA₁ h)

#print axioms from_CA₁
#print axioms to_CA₁
#print axioms bound_CA₁
end
end GapStudy.RealClock
