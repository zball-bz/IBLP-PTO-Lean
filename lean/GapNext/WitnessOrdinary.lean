import GapNext.WitnessReflection
import GapNext.LabelsOrdinary

/-! The test accepts only genuinely well-founded relations. A placement of the full standard weak model transfers induction back even when the interpreted real collection is smaller. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}


namespace Standard
open ThreeSort.Arithmetic

variable {R : Raw (Eliminate.relation H)}

theorem true_arithmetic (ν : ℕ ≃ Num V)
    (h : ∀ i x y, Eliminate.relation H i (ν x) (ν y) ↔ standard i x y) :
    Transfer standard (Eliminate.relation H) (fun _ => False) := by
  have s (φ : Fml) (p : φ.Pure) (σ : ℕ → ℕ) :
      φ.Real (Eliminate.relation H) (fun _ => False) (ν ∘ σ) ↔
        φ.Real standard (fun _ => False) σ := by
    induction φ generalizing σ with
    | eq => exact ν.injective.eq_iff
    | rel => exact h _ _ _
    | pred => exact p.elim
    | neg _ ih => exact not_congr (ih p _)
    | and _ _ ih jh => exact and_congr (ih p.1 _) (jh p.2 _)
    | ex i f ih =>
      rw [Fml.Real,Fml.Real,←ν.exists_congr_right]
      refine exists_congr fun y => ?_
      rw [←ih p,Checker.compose]
  refine ⟨standard_names,?_⟩
  intro φ p b σ
  have v := (s φ p (ν.symm ∘ σ)).mpr (b _)
  rwa [←comp_assoc,Equiv.self_comp_symm,id_comp] at v

theorem accepted (R : Raw (Eliminate.relation H)) (t : Transfer standard (Eliminate.relation H)
    (fun _ => False)) (b : Tables.Satisfies V Tables.finiteBase)
    (e : ℕ) (p : standard Checker.index e e) :
    Induct (Reals V) (Numeric.Edge R (Numeric.num R e)) := by
  by_contra h
  apply Checker.with_model (D:=fun i => (Numeric.num R i).val) (V:=V) _ p
  refine ⟨?_,(Test.at_zero H R).mpr rfl,fun _ => (Test.at_succ H R _).mpr rfl,
    (Test.at_fail H R _).mpr h⟩
  intro φ l
  rcases List.mem_cons.mp (show φ ∈ Test.fixed from l) with rfl|r
  · exact (Bare.valid_translation H _).mpr (number_valid t Numeric.true_sentence)
  exact b _ r

theorem restricted (S : Chain V 0)
    (ν : ℕ ≃ Num S.rel)
    (h : ∀ i x y, Eliminate.relation S.core i (ν x) (ν y) ↔ standard i x y)
    (e : ℕ) (p : standard Checker.index e e) :
    Descent.OnDomain (Eliminate.relation S.core) (Reals S.rel) (some e.unpair.1) e.unpair.2 := by
  letI : Nonempty S.Obj := ⟨S.om⟩
  letI : Nonempty (Num S.rel) := ⟨ν 0⟩
  have f := Bare.Reglue.arithmetic S.core
  obtain ⟨R,_⟩ := f.pa
  have a := true_arithmetic ν h
  have b : Tables.Satisfies S.rel Tables.finiteBase :=
    Tables.of_cut (RealGap.same_models.mpr (by
      rintro _ (rfl|q)
      · exact (Bare.Reglue.Syntax.cover_valid S.core S.index).mpr S.exhaust
      exact S.counter.1 _ q))
  have u := accepted R a b e p
  obtain ⟨X,t⟩ := f.existsSet
  have w := (Numeric.accurate.2 R _ _ _).mp
    (number_valid a Numeric.true_sentence (fun _ => R.zero) (fun _ => X) (fun _ => t))
  apply (Descent.restrict_iff f _ _).mp
  have r : Numeric.Edge R (Numeric.num R e) =
      Descent.restrict (Eliminate.relation S.core) (some e.unpair.1) e.unpair.2 := by
    have j := (Numeric.good f R).paired e.unpair.1 e.unpair.2
    rw [Nat.pair_unpair] at j
    funext x y
    apply propext
    rw [Numeric.Edge,←j,R.left_pair,R.right_pair,Numeric.read_fixed f w,Numeric.read_fixed f w,
      Numeric.read_fixed f w]
    rfl
  rwa [←r]

#print axioms restricted
end Standard
end GapStudy.GapNext.Ceiling
