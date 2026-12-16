import GapNext.WitnessLogic

/-! Every individual weak-recursion derivation rules out a countermodel for its own request. This is a statement over arbitrary domains and arbitrary, possibly nonstandard, numbers. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Test
noncomputable section

structure Model (V : ℕ → U → U → Prop) (f : ℕ → U) (n : ℕ) : Prop where
  rules : Tables.Satisfies V fixed
  start : At V zero (fun _ => f 0)
  next : ∀ i, At V succ (step (f i) (f (i+1)))
  bad : At V fail (fun _ => f n)

theorem interpreted (H : HeadData V) (R : Raw (Eliminate.relation H))
    {f : ℕ → U} {n : ℕ} (M : Model V f n) (i : ℕ) : f i=(Numeric.num R i).val := by
  induction i with
  | zero => exact (at_zero H R).mp M.start
  | succ i ih =>
    have p := M.next i
    rw [ih] at p
    exact (at_succ H R _).mp p

theorem excludes (Q : Declared.Order) (h : ThreeSort.Arithmetic.derives Weak.W Q)
    {f : ℕ → U} (M : Model V f (Numeric.request Q)) : False := by
  letI : Nonempty U := ⟨f 0⟩
  have b : Tables.Satisfies V Tables.finiteBase :=
    fun p e => M.rules _ (List.mem_cons_of_mem _ e)
  obtain ⟨A,L⟩ := RealGap.models_cut.mp (Tables.exact.mp b)
  let H := A.toHeadData
  letI : Nonempty (Num V) := ⟨⟨_,(H.numbers _).mpr H.least.1.1.choose_spec.1⟩⟩
  have a := Bare.Reglue.arithmetic H
  obtain ⟨R,_⟩ := a.pa
  have w := (Bare.valid_translation H Numeric.sentence).mp (M.rules _ List.mem_cons_self)
  obtain ⟨X,t⟩ := a.existsSet
  have e := (Numeric.accurate.2 R _ _ _).mp (w (fun _ => R.zero) (fun _ => X) (fun _ => t))
  have q := M.bad
  rw [interpreted H R M] at q
  have no := (at_fail H R _).mp q
  rw [Numeric.edge_fixed a e,Descent.restrict_iff a] at no
  exact no ((Bare.valid_wo H Q).mp
    (sound ((basis_wo Q).mpr h) (fun _ u => (Set.notMem_empty _ u).elim) b)).2

#print axioms excludes
end
end Test
end GapStudy.GapNext.Ceiling
