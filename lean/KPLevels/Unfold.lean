import KPLevels.RealTheory
import ZThree.Recursion

/-! Substitution for low formulas with a uniformly readable
family argument. It costs no new family quantifier to replace a
test of membership by its actual bounded-history definition. -/
namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}
open Local
open OmegaY.PTO.Gap.SetTree (Term)
variable {X Y : Type} {Γ : Local.Ctx M X} {Δ : Local.Ctx M Y} {π : Y → X}

structure LocalRead (Γ : Local.Ctx M X) (v : X → ThreeSort.Env M) : Prop where
  nums : ∀i, Term Γ.num (fun w => (v w).n i)
  reals : ∀i, Term Γ.real (fun w => (v w).r i)
  uses : ∀i, ∀ {Y : Type} {Δ : Local.Ctx M Y} (π : Y → X), Local.Map Δ Γ π →
    ∀x, Term Δ.real x → Simple Δ (fun y => M.upper (x y) ((v (π y)).f i))

namespace LocalRead
variable {v : X → ThreeSort.Env M} (h : LocalRead Γ v)
include h

theorem evaluate (p : Low) : Simple Γ (fun x => p.eval (v x)) := by
  induction p generalizing X with
  | eq i j => exact Simple.eq (h.nums _) (h.nums _)
  | rel k i j => exact Simple.rel k (h.nums _) (h.nums _)
  | mem i j => exact Simple.mem (h.nums _) (h.reals _)
  | elem i j => exact h.uses j id (Local.Map.refl _) _ (h.reals _)
  | neg _ ih => exact (ih h).neg
  | and _ _ ih jh => exact (ih h).and (jh h)
  | all k p ih =>
    cases k with
    | num =>
      apply Local.allN (R:=fun x n => p.eval ((v x).bind .num n))
      intro Y Δ π m n a
      apply ih (v:=fun y => (v (π y)).bind .num (n y))
      refine ⟨?_,fun j => m.real (h.reals _),?_⟩
      · intro i;cases i with
        | zero => exact a
        | succ j => exact m.num (h.nums _)
      intro i Z Θ ρ l x t
      exact h.uses i _ (m.trans l) _ t
    | real =>
      apply Local.allR (R:=fun x n => p.eval ((v x).bind .real n))
      intro Y Δ π m n a
      apply ih (v:=fun y => (v (π y)).bind .real (n y))
      refine ⟨fun j => m.num (h.nums _),?_,?_⟩
      · intro i;cases i with
        | zero => exact a
        | succ j => exact m.real (h.reals _)
      intro i Z Θ ρ l x t
      exact h.uses i _ (m.trans l) _ t

end LocalRead

variable (B : Local.Ground M) (I E : M.F)
def strictly (F : M.F) (i z : M.R) :=
  M.upper z F ∧ ∃j, M.upper j I ∧ B.edge E j i ∧ ∃x, B.pair j x=z

theorem strictly_def {f : X → M.F} {i z : X → M.R}
    (a : Term Γ.fam f) (u : Term Γ.real i) (v : Term Γ.real z) :
    Simple Γ (fun w => strictly B I E (f w) (i w) (z w)) := by
  unfold strictly
  refine (Simple.elem v a).and (Local.exR ?_)
  intro Y Δ π m j x
  refine (Simple.elem x (Term.const _)).and
    ((B.edge_def (Term.const _) x (m.real u)).and (Local.exR ?_))
  intro Z Θ ρ k y e
  exact B.pair_def (k.real x) e ((m.trans k).real v)

theorem restricted (F : M.F) (i : M.R) : ∃G, Restricts B I E F i G :=
  unary_family B.low (P:=strictly B I E F i) (fun v => strictly_def B I E (.const _) (.const _) v)

def part (F : M.F) (i : M.R) : M.F := (restricted B I E F i).choose

theorem part_iff (F : M.F) (i : M.R) : Restricts B I E F i (part B I E F i) :=
  (restricted B I E F i).choose_spec

theorem part_unique {F G : M.F} {i : M.R}
    (e : ∀j, M.upper j I → B.edge E j i → ∀x, B.edge F j x ↔ B.edge G j x) :
    part B I E F i=part B I E G i := by
  apply M.fam_ext
  intro z
  rw [part_iff B I E F i,part_iff B I E G i]
  apply and_congr_left
  rintro ⟨j,m,k,x,rfl⟩
  exact e _ m k x

theorem part_eval (p : Low) (ρ : ThreeSort.Env M) {f : X → M.F} {i x : X → M.R}
    (a : Term Γ.fam f) (b : Term Γ.real i) (c : Term Γ.real x) :
    Simple Γ (fun y => p.eval (input ρ (i y) (x y) (part B I E (f y) (i y)))) := by
  apply LocalRead.evaluate
  refine ⟨fun _ => .const _,?_,?_⟩
  · intro j
    match j with
    | 0 => exact c
    | 1 => exact b
    | _+2 => exact .const _
  intro j Y Δ π m z u
  cases j with
  | zero =>
    exact (strictly_def B I E (m.fam a) (m.real b) u).congr fun y =>
      (part_iff B I E _ _ _).symm
  | succ j => exact Simple.elem u (Term.const _)

#print axioms part_eval
end
end GapStudy.RealClock
