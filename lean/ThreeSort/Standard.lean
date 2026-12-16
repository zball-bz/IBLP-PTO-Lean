import ThreeSort.Henkin

/-! A standard model and soundness for arbitrary WO claims, before
restricting the spectrum to known recursive well-orders. -/
namespace GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function

abbrev ordinary : Model where
  N := ℕ
  R := ℕ → Prop
  F := (ℕ → Prop) → Prop
  num := ⟨0⟩
  real := ⟨fun _ => False⟩
  fam := ⟨fun _ => False⟩
  pred := standard
  lower n r := r n
  upper r f := f r
  real_ext := fun h => funext fun x => propext (h x)
  fam_ext := fun h => funext fun x => propext (h x)

theorem all_reals (P : ℕ → Prop) : Reals ordinary P := ⟨P,rfl⟩

theorem all_ca : FullCA ordinary := by
  intro k p ρ
  cases k with
  | num => exact ⟨fun n => p.eval (ρ.bind .num n),fun _ => Iff.rfl⟩
  | real => exact ⟨fun x => p.eval (ρ.bind .real x),fun _ => Iff.rfl⟩

theorem all_arithmetic : Numeric ordinary := by
  refine ⟨⟨fun _ => False,all_reals _⟩,?_⟩
  intro p h
  change Valid standard (Reals ordinary) p
  cases h with
  | number h =>
    obtain ⟨l,t⟩ := pa_correct _ h
    intro ρ η _
    exact (Formula.forget_real _ l standard (Reals ordinary) (fun _ => False) ρ η).mpr (t ρ)
  | induction =>
    apply induction_valid
    rw [standard_less]
    exact fun P _ f n => Nat.strong_induction_on n f
  | @comp q x X _ e =>
    intro ρ η _
    let A := fun a => q.Real standard (Reals ordinary) (update ρ x a) η
    refine ⟨A,all_reals A,?_⟩
    rw [real_all]
    intro n
    simp only [Real,real_imp,update_self,real_updateSet e]
    exact ⟨id,id⟩

theorem consistent : ¬ Derives (calculus base woAll) Tagged.Z (.neg (.eq 0 0)) := by
  intro p
  exact sound p (base_back all_arithmetic) (Z_back all_ca)
    (fun _ => Tagged.Carrier.n 0) (fun _ _ => False) (fun _ => trivial) rfl

/-- No well-order hypothesis on the index. All numerical predicates
in this conclusion have their actual standard interpretations. -/
theorem wo_sound (d : Option ℕ) (r : ℕ)
    (p : Derives (calculus base woAll) Tagged.Z (liftFormula (Descent.declaredWO d r))) :
    IsWellOrder {n // Descent.inside standard d n}
      (fun x y => standard r x.val y.val) := by
  have v := (lift_back ordinary _).mp (sound p (base_back all_arithmetic) (Z_back all_ca))
  have h : ModelOf paBase standard (Reals ordinary) := all_arithmetic
  obtain ⟨lin,ind⟩ := (Descent.declared_real h _ _).mp
    (v (fun _ => 0) (fun _ _ => False) (fun _ => all_reals _))
  refine {trichotomous := lin.trichotomous,wf := ⟨?_⟩}
  let R := fun x y : {n // Descent.inside standard d n} => standard r x.val y.val
  let P := fun n => ∀ u : Descent.inside standard d n, Acc R ⟨n,u⟩
  have a : ∀ n, Descent.inside standard d n → P n := by
    apply ind P (all_reals P)
    intro n _ prior i
    exact Acc.intro _ fun y e => prior y.val y.property e y.property
  exact fun x => a x.val x.property x.property

theorem fragment_sound (j : ℕ) (d : Option ℕ) (r : ℕ)
    (p : Derives (calculus base woAll) (Tagged.T j)
      (liftFormula (Descent.declaredWO d r))) :
    IsWellOrder {n // Descent.inside standard d n}
      (fun x y => standard r x.val y.val) :=
  wo_sound d r (p.mono (Tagged.included j))

#print axioms all_ca
#print axioms all_arithmetic
#print axioms consistent
#print axioms wo_sound
#print axioms fragment_sound
end GapStudy.ThreeSort.Arithmetic
