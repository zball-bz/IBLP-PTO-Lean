import GapNext.IterateGiven

/-! Uniform numerical induction for every accepted request, including a nonstandard request interpreted at a represented cut. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Spec
open Checker
noncomputable section
variable (T : Spec)

variable {blocks : ℕ} {C : SetCut V blocks}

theorem unsat {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}
    (a : Transfer standard W P) (R : Raw W) (e : N) (h : W T.index e e)
    (w : ∀ m, ∃ B, Responses T.task.schema R e m B ∧ Checker.Prefix R m B) : False := by
  obtain ⟨n,m,q,p⟩ := T.check.unsatisfied a R e h
  obtain ⟨B,t,b,u⟩ := w m
  obtain ⟨r,l,v⟩ := p b
  have g := (q r l)
  obtain ⟨k,l,y,z⟩ := Build.base_fits _ g
  exact v ((Gate.agree g u).mpr ((Build.correct _).mpr (t r k l y z (Build.fits _ g))))

theorem responds (R : Raw C.outside) {e : Num V}
    (h : Given T.task.schema R C.view C.digits e) (m : Num V) :
    ∃ B, Responses T.task.schema R e m B ∧ Checker.Prefix R m B := by
  obtain ⟨f,_,p⟩ := C.arbitrarily_long R T.task.schema m
  exact ⟨_,answer (C.arithmetic R) h p,C.coded R T.task.schema f m⟩

theorem reflects (A : Transfer standard C.outside (fun _ => False))
    (b : Tables.Satisfies C.view T.list) (R : Raw C.inside) (e : Num C.rel)
    (h : C.inside T.index e e) : Induct (Reals C.rel) (Numeric.Edge R e) := by
  obtain ⟨i,rfl⟩ := C.nums.surjective e
  letI : Nonempty (Num V) := ⟨i⟩
  obtain ⟨S,_⟩ := (Bare.Reglue.arithmetic C.head).pa
  by_contra u
  have a := T.given S R (SetCut.internal_truth A) b i u
  exact T.unsat A S i ((C.reads _ _ _).mp h) (T.responds S a)

#print axioms reflects
end
end Spec
end GapStudy.GapNext.Iterate
