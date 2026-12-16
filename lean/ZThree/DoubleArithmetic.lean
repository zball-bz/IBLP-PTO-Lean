import ZThree.DoubleFields

/-! All numerical axioms hold in the represented arithmetic. The
calculation of a fixed bounded formula supplies the needed low
comprehension with parameters, including arbitrary old families. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
open Arithmetic OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula

namespace Frame
variable (A : Frame W)

theorem low_ca : LowRealCA A.view := by
  intro p ρ
  let u := A.code ρ
  have e : Plain W (OneArg D) (fun x => A.value (u.bind .num x) p) :=
    A.value_plain p ((A.code_given ρ).bind .num (Mark.id W))
  obtain ⟨x,h,k⟩ := e.fast.sep A.nums.omega
  refine ⟨A.real h (fun _ b => ((k _).mp b).1),fun n => ?_⟩
  have t := A.value_iff p (ρ.bind .num n)
  erw [A.code_bind] at t
  exact (k _).trans ((and_iff_right (nat_mem D n)).trans t)

theorem numeric : Numeric A.view := by
  letI := M.num
  obtain ⟨x⟩ := A.view.real
  have v := D.B.ar.model
  refine ⟨⟨_,x,rfl⟩,?_⟩
  intro p h
  cases h with
  | number t =>
    have l := (pa_correct _ t).1
    intro ρ η z
    have a := v.base _ (.number t) ρ η (fun i => A.inherited (z i))
    exact (Formula.forget_real _ l M.pred (Reals A.view) (fun _ => False) ρ η).mpr
      ((Formula.forget_real _ l M.pred (Reals M) (fun _ => False) ρ η).mp a)
  | induction => exact induction_valid fun V z => v.ti V (A.inherited z)
  | @comp q x X _ h => exact Inner.lower_full A.low_ca q x X h

end Frame
#print axioms Frame.numeric
end GapStudy.ThreeSort.Double
