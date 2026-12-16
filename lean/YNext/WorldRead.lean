import YNext.OuterReal

/-! Translate every first-order finite-geometry test into a bounded
formula in the bare outer model, uniformly over its nonstandard
numbers. Arithmetic expressions are those of PanelA and ZThree. -/
namespace YNext.Inside
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Levels Check Bare
open GapStudy GapStudy.History
open GapStudy.ThreeSort.Local
open IBLP
open scoped Classical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {P : Presentation}
variable {X : Diagram}

variable {B : Case n}

namespace Case
open BoundedDef
variable {Y Z : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)}
variable {x y : Y → B.N}


abbrev Val (B : Case n) (i : B.N) := i.val

theorem named_rel (p : Calc B.H Γ x) (q : Calc B.H Γ y) (i : ℕ) :
    Def B.V Γ (fun a => B.W i (x a) (y a)) := by
  obtain ⟨g,h⟩ := TestGraphs.graph B.H i _ (B.names.dom i) (B.names.ok i)
  exact (Eval.useNum (H:=B.H) p (Eval.useNum (H:=B.H) (q.fst nat)
    (Def.entry (.const g.val) ((Term.snd Γ nat).fst nat) (Term.snd _ nat)))).congr
    (fun _ => (h _ _).symm)

theorem expr (p : Arith.Expr Z) (σ : Y→Z→B.N) (a : ∀ i, Calc B.H Γ (fun x => σ x i)) :
    Def B.V Γ (fun x => p.eval B.A (σ x)) := by
  induction p generalizing Y with
  | eq i j => exact Eval.num_eq (a i) (a j)
  | rel n i j => exact named_rel (a i) (a j) n
  | neg _ ih => exact (ih σ a).neg
  | and _ _ ih jh => exact (ih σ a).and (jh σ a)
  | ex _ ih =>
    refine (ih (Y:=Y×B.N) (Γ:=up Γ nat) (fun x => Arith.adjoin (σ x.1) x.2) ?_).ex
      (BoundedDef.numbers B.H)
    rintro (_|i)
    · exact Eval.number B.H (Term.snd Γ nat)
    exact (a i).fst nat

theorem formula {C : Arith.Context} {P : Arith.Pred C} (p : Arith.Def C P)
    (σ : Y→C.args B.A) (m : ∀ i, Calc B.H Γ (fun x => C.read B.A (σ x) i)) :
    Def B.V Γ (fun x => P B.A (σ x)) := by
  obtain ⟨w,h⟩ := p
  exact (expr w _ m).congr (fun x => h B.A (σ x))

theorem unary {F : Arith.Arrow} (p : Arith.DefArrow F) (u : Calc B.H Γ x) :
    Calc B.H Γ (fun z => F B.A (x z)) := by
  have a := (p ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty)).term).eq
    (Arith.Mark.snd (Arith.up Arith.empty)).term
  refine formula (B:=B) (Γ:=up Γ nat) a (fun t : Y×B.N => (((),x t.1),t.2)) ?_
  rintro (_|(_|i))
  · exact Eval.number _ (Term.snd _ _)
  · exact u.fst _
  exact nomatch i

theorem binary {F : Arith.Binary} (p : Arith.DefBinary F) (u : Calc B.H Γ x) (v : Calc B.H Γ y) :
    Calc B.H Γ (fun z => F B.A (x z) (y z)) := by
  have a := (p (((Arith.Carries.fst _).trans (Arith.Carries.fst _)).mark
    (Arith.Mark.snd Arith.empty)).term
      ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty))).term).eq
        (Arith.Mark.snd (Arith.up (Arith.up Arith.empty))).term
  refine formula (B:=B) (Γ:=up Γ nat) a (fun t : Y×B.N => ((((),x t.1),y t.1),t.2)) ?_
  rintro (_|(_|(_|i)))
  · exact Eval.number _ (Term.snd _ _)
  · exact v.fst _
  · exact u.fst _
  exact nomatch i

theorem taught (T : Table B) (u : Calc B.H Γ x) :
    Def B.V Γ (fun z => T.good (x z)) :=
  Eval.useNum (H:=B.H) u (Def.mem (Term.snd Γ nat) (.const T.G.val))

#print axioms expr
#print axioms binary
end Case
end
end YNext.Inside
