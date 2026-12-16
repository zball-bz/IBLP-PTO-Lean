import GapNext.IterateSpec

/-! Every external derivation over the selected theory produces a standard natural number accepted by the corresponding checker. -/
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

theorem excludes (Q : Declared.Order) (h : proves T.theory Q)
    {f : ℕ → U} (b : Given T.task.schema Raw.standardModel V f (Numeric.request Q)) : False := by
  letI : Nonempty U := ⟨f 0⟩
  obtain ⟨⟨H⟩,L⟩ := T.read (fun p e => b.fixed _ (List.mem_cons_of_mem _ e))
  letI : Nonempty (Num V) := ⟨⟨_,(H.numbers _).mpr H.least.1.1.choose_spec.1⟩⟩
  have a := Bare.Reglue.arithmetic H
  obtain ⟨R,_⟩ := a.pa
  have w := (Bare.valid_translation H Numeric.sentence).mp
    (b.fixed _ List.mem_cons_self)
  obtain ⟨X,t⟩ := a.existsSet
  have e := (Numeric.accurate.2 R _ _ _).mp (w (fun _ => R.zero) (fun _ => X) (fun _ => t))
  have f_eq (i) : f i=(Numeric.num R i).val := by
    induction i with
    | zero => exact (Test.at_zero H R).mp b.start
    | succ i ih =>
      have p : Test.At V Test.succ (Test.step (f i) (f (i+1))) := b.step i
      rw [ih] at p
      exact (Test.at_succ H R _).mp p
  have q := b.fail
  rw [f_eq] at q
  have no := (Test.at_fail H R _).mp q
  rw [Numeric.edge_fixed a e,Descent.restrict_iff a] at no
  exact no ((Bare.valid_wo H Q).mp
    (sound h (fun _ u => (Set.notMem_empty _ u).elim) L)).2

theorem certified (Q : Declared.Order) (h : proves T.theory Q) :
    standard T.index (Numeric.request Q) (Numeric.request Q) := by
  rw [index,check,Gate.code_spec]
  apply Gate.compact
  rintro ⟨A,u⟩
  obtain ⟨U,V,f,M⟩ := T.quotient fun r => (Build.correct _).mp (u r)
  exact T.excludes Q h M

#print axioms certified
end
end Spec
end GapStudy.GapNext.Iterate
