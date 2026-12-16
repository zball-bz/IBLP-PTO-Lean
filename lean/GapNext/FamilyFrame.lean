import GapNext.SimpleStep
import OneYTruth.BareGap.First

/-! Finite expansions by actual family parameters. The ordinal sort is a singleton.
No arithmetical truth assumption or coding of arbitrary family quantifiers is used. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

namespace Finite
open Local
open SetTree (Term)
variable {n : ℕ} (F : Fin n → M.F) {X : Type} {Γ : Ctx M X}

def frame : Aux.Frame 0 n 1 M.N M.R Unit where
  eqN := Eq
  test := M.pred
  mem := M.lower
  eqO := Eq
  lt := fun _ _ => False
  rel i _ a := M.upper (a.real 0) (F i)

theorem constant (Γ : Ctx M X) (p : Prop) : Simple Γ (fun _ => p) := by
  by_cases h : p
  · exact (Simple.top Γ).congr fun _ => by simp [h]
  exact (Simple.bot Γ).congr fun _ => by simp [h]

theorem atom {v : X → Aux.Val M.N M.R Unit}
    (u : ∀ i, Term Γ.num (fun x => (v x).num i)) (w : ∀ i, Term Γ.real (fun x => (v x).real i))
    (a : Aux.Atom 0 n 1) : Simple Γ (fun x => (frame F).atom (v x) a) := by
  cases a with
  | bot => exact Simple.bot _
  | numEq i j => exact Simple.eq (u i) (u j)
  | test t i j => exact Simple.rel t (u i) (u j)
  | mem i j => exact Simple.mem (u i) (w j)
  | call i _ b => exact Simple.elem (w (b.real 0)) (Term.const (F i))
  | same i j => exact (Simple.top Γ).congr fun _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  | below => exact Simple.bot Γ
  | legal => exact (Simple.top Γ).congr fun _ =>
      ⟨fun _ _ _ _ => Or.inr (Subsingleton.elim _ _),fun _ => trivial⟩
  | past => exact (Simple.bot Γ).congr fun _ =>
      ⟨False.elim, fun ⟨_,_,_,k⟩ => k⟩

theorem holds {v : X → Aux.Val M.N M.R Unit}
    (u : ∀ i, Term Γ.num (fun x => (v x).num i)) (w : ∀ i, Term Γ.real (fun x => (v x).real i))
    (p : Aux.F 0 n 1) : Simple Γ (fun x => (frame F).holds (v x) p) := by
  induction p generalizing X with
  | atom a => exact atom F u w a
  | imp a b s t => exact (s u w).imp (t u w)
  | all k i p h =>
    cases k with
    | num =>
      simp only [Aux.Frame.holds]
      apply allN
      intro Y Δ π m f e
      refine h (v:=fun y => {v (π y) with num := update (v (π y)).num i (f y)}) ?_
        (fun j => m.real (w j))
      intro j
      by_cases a : j=i
      · subst j
        simpa using e
      simpa only [update_of_ne a,Function.comp_def] using m.num (u j)
    | set =>
      simp only [Aux.Frame.holds]
      apply allR
      intro Y Δ π m f e
      refine h (v:=fun y => {v (π y) with real := update (v (π y)).real i (f y)})
        (fun j => m.num (u j)) ?_
      intro j
      by_cases a : j=i
      · subst j
        simpa using e
      simpa only [update_of_ne a,Function.comp_def] using m.real (w j)
    | ord =>
      exact (h (Γ:=Γ) (v:=fun x => {v x with ord := update (v x).ord i ()}) u w).congr
        fun _ => ⟨fun l _ => l,fun l => l ()⟩

theorem plain (B : Local.Ground M) : Aux.Plain (frame F) := by
  refine ⟨fun _ _ => Iff.rfl,fun v i _ p _ => ?_⟩
  have h := holds F (Γ:=numCtx M) (v:=fun a => {v with num := update v.num i a})
    (by
      intro j
      by_cases e : j=i
      · subst j
        simp only [update_self]
        exact numId M
      simpa only [update_of_ne e] using (Term.const (t:=(numCtx M).num) (v.num j)))
    (fun _ => Term.const _) p
  obtain ⟨x,e⟩ := h.realizeN B.low
  exact ⟨x,funext fun i => propext (e i)⟩

#print axioms plain
end Finite
end GapStudy.GapNext.Weak

