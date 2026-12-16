import YNext.FiniteMap

/-! The local version of numerical definability. Its constants
must already be available in a clock window. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage mark Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}


abbrev Number (B : Case n) (Γ : Set (Y→B.U)) (f : Y→B.N) := Local.Calc B.H Γ f
abbrev Object (B : Case n) (Γ : Set (Y→B.U)) (f : Y→B.O) := Eval B.H Γ (Clock.slot B) f
abbrev Place (B : Case n) (Γ : Set (Y→B.U)) (f : Y→Ord B) := Local.Point B.H Γ f

theorem named_rel (p : Number B Γ x) (q : Number B Γ y) (i : ℕ) :
    Def B.H Γ (fun a => B.W i (x a) (y a)) := by
  obtain ⟨g,h⟩ := TestGraphs.graph B.H i _ (B.names.dom i) (B.names.ok i)
  exact (Eval.useNum (H:=B.H) p (Eval.useNum (H:=B.H) (q.fst Local.nat)
    (Def.entry (Term.const _ (.old g.property)) ((Term.snd B.H Γ Local.nat).fst Local.nat) (Term.snd B.H _ Local.nat)))).congr
    (fun _ => (h _ _).symm)

theorem expr (p : Arith.Expr Z) (σ : Y→Z→B.N) (a : ∀ i, Number B Γ (fun x => σ x i)) :
    Def B.H Γ (fun x => p.eval B.A (σ x)) := by
  induction p generalizing Y with
  | eq i j => exact Eval.num_eq (a i) (a j)
  | rel n i j => exact named_rel (a i) (a j) n
  | neg _ ih => exact (ih σ a).neg
  | and _ _ ih jh => exact (ih σ a).and (jh σ a)
  | ex _ ih =>
    refine (ih (Y:=Y×B.N) (Γ:=up Γ Local.nat) (fun x => Arith.adjoin (σ x.1) x.2) ?_).ex
      (Local.numbers B.H)
    rintro (_|i)
    · exact Eval.number B.H (Term.snd B.H Γ Local.nat)
    exact (a i).fst Local.nat

theorem formula {C : Arith.Context} {P : Arith.Pred C} (p : Arith.Def C P)
    (σ : Y→C.args B.A) (m : ∀ i, Number B Γ (fun x => C.read B.A (σ x) i)) :
    Def B.H Γ (fun x => P B.A (σ x)) := by
  obtain ⟨w,h⟩ := p
  exact (expr w _ m).congr (fun x => h B.A (σ x))

theorem unary {F : Arith.Arrow} (p : Arith.DefArrow F) (u : Number B Γ x) :
    Number B Γ (fun z => F B.A (x z)) := by
  have a := (p ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty)).term).eq
    (Arith.Mark.snd (Arith.up Arith.empty)).term
  refine formula (B:=B) (Γ:=up Γ Local.nat) a (fun t : Y×B.N => (((),x t.1),t.2)) ?_
  rintro (_|(_|i))
  · exact Eval.number _ (Term.snd B.H _ _)
  · exact u.fst _
  exact nomatch i

theorem binary {F : Arith.Binary} (p : Arith.DefBinary F) (u : Number B Γ x) (v : Number B Γ y) :
    Number B Γ (fun z => F B.A (x z) (y z)) := by
  have a := (p (((Arith.Carries.fst _).trans (Arith.Carries.fst _)).mark
    (Arith.Mark.snd Arith.empty)).term
      ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty))).term).eq
        (Arith.Mark.snd (Arith.up (Arith.up Arith.empty))).term
  refine formula (B:=B) (Γ:=up Γ Local.nat) a (fun t : Y×B.N => ((((),x t.1),y t.1),t.2)) ?_
  rintro (_|(_|(_|i)))
  · exact Eval.number _ (Term.snd B.H _ _)
  · exact v.fst _
  · exact u.fst _
  exact nomatch i

theorem taught (T : Case.Table B) (u : Number B Γ x) :
    Def B.H Γ (fun z => T.good (x z)) :=
  Eval.useNum (H:=B.H) u (Def.mem (Term.snd B.H Γ Local.nat) (Term.const _ (.old T.G.property)))



#print axioms expr
#print axioms binary
end
end YNext.Inside.Language
