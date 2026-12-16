import YNext.Moment

/-! The order embedding of the old triangle and its finite offsets
are locally readable inside the two successor levels of a clock. -/
namespace YNext.Inside.Clock
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical (Axis)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


abbrev Calc (B : Case n) (Γ : Set (Y→B.U)) (x : Y→Stage B) := Local.Eval B.H Γ (mark B) x

namespace Calc
variable {x y : Y→Stage B}

theorem keep (a : Term B.H Γ (mark B ∘ x)) : Calc B Γ x :=
  Local.Eval.of_term HullTriangle.mark_inj a

theorem constant (w : Stage B) : Calc B Γ (fun _ => w) :=
  keep (Term.const B.H (.old (HeadClock.obj B.H w).property))

theorem use (a : Calc B Γ x) {P : Y×Stage B→Prop} (b : Def B.H (up Γ (mark B)) P) :
    Def B.H Γ (fun w => P (w,x w)) := Local.Eval.bind a (cover B) b

theorem next (a : Calc B Γ x) : Calc B Γ (fun w => HeadClock.next B.H (x w)) :=
  use (Local.Eval.fst a (mark B)) (Local.Triangle.next_def (x:=Prod.snd)
    (y:=Prod.snd ∘ Prod.fst) (Term.snd B.H _ _) ((Term.snd B.H Γ _).fst _))

theorem rank (a : Calc B Γ x) (b : Calc B Γ y) :
    Calc B Γ (fun w => HullTriangle.rank (x w) (y w)) := by
  let Δ := up Γ (mark B)
  exact use (a.fst (mark B)) (use ((b.fst (mark B)).fst (mark B))
    (Local.Triangle.rank_def (x:=Prod.snd ∘ Prod.fst) (y:=Prod.snd)
      (z:=Prod.snd ∘ Prod.fst ∘ Prod.fst)
      ((Term.snd B.H Δ _).fst _) (Term.snd B.H _ _) (((Term.snd B.H Γ _).fst _).fst _)))

theorem padded (a : Calc B Γ x) (i : ℕ) : Calc B Γ (fun w => pad B i (x w)) := by
  induction i with
  | zero => exact a
  | succ i h => exact next h

theorem pair (a : Calc B Γ x) (i : Fin m) : Calc B Γ (fun w => pairTime B (x w) i) :=
  rank (padded a _) (constant _)

theorem local_tick (a : Calc B Γ x) (b : Calc B Γ y) (i : Fin m) (j : Fin 3) :
    Calc B Γ (fun w => localTime B (x w) i (y w) j) :=
  pair (rank (pair a i) b) j

theorem at_tick (a : Calc B Γ x) (b : Calc B Γ y) (i j : Fin m) :
    Def B.H Γ (fun w => (i,x w)=(j,y w)) :=
  ((Def.constProp B.H (i=j)).and (use b a)).congr fun _ => (iff_of_eq (Prod.mk.injEq ..)).symm

theorem on_axis (a : Calc B Γ x) : Local.Point B.H Γ (fun w => (x w).val) := by
  refine use (a.fst Axis.val) (P:=fun t => t.2.val=t.1.2) ?_
  exact (Def.eq (Term.snd B.H _ _) ((Term.snd B.H Γ _).fst _)).congr
    (fun _ => Canonical.Axis.injective.eq_iff)

end Calc

#print axioms Calc.local_tick
end
end YNext.Inside.Clock
