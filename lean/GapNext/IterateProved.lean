import GapNext.IterateDominates

/-! The internal no-path argument is uniform in the accepted request. An auxiliary use of arithmetic truth is isolated here. -/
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
variable (T : Spec)

theorem universal {k : ℕ} {C : SetCut V k} (e : Reliable T)
    (b : Tables.Satisfies C.view T.list) (A : Transfer standard C.outside (fun _ => False)) :
    Bare.Holds C.head (Declared.ofFull (T.witness e)) := by
  letI : Nonempty (Num C.rel) :=
    ⟨⟨_,(C.core.numbers _).mpr C.core.least.1.1.choose_spec.1⟩⟩
  have l := SetCut.internal_truth A
  have m := SetCut.model A
  have d : IsStrictTotalOrder ℕ (standard (indexOf T.program)) := by
    rw [T.program_iff Universal.S]
    exact T.strict _
  have t := T.controls m (fun R i p => T.reflects A b R i p)
  apply C.back
  refine ⟨linearSubset l d (Descent.inside C.inside none),?_⟩
  intro P h q x _
  exact t P h (fun i ih => q i trivial (fun j _ b => ih j b)) x

noncomputable def extended (k : ℕ) := plus (k+2) ∪ ax '' numberTruth

theorem pure_extended {p : Formula} {k : ℕ} (h : p∈extended k) : p.firstOrder := by
  rcases h with h|⟨q,_,rfl⟩
  · exact plus_pure h
  exact ax_pure q

theorem auxiliary {k : ℕ} (e : Reliable T)
    (g : ∀ {X : Type} {W : ℕ → X → X → Prop} (C : SetCut W k), Tables.Satisfies C.view T.list) :
    proves (extended k) (Declared.ofFull (T.witness e)) := by
  apply (Bare.proof_iff (fun _ h => pure_extended h) _).mpr
  intro U inst V h
  obtain ⟨M,a⟩ := (plus_models _).mp (fun _ p => h _ (.inl p))
  obtain ⟨C,rfl⟩ := set_cut_at M a
  have m := Bare.Reglue.arithmetic C.head
  have t : ModelOf numberTruth C.outside (Reals V) := by
    refine ⟨m.existsSet,?_⟩
    intro p v
    cases v with
    | number v => exact (Bare.valid_translation C.head p).mp (h _ (.inr ⟨p,v,rfl⟩))
    | induction => exact m.base _ .induction
    | comp q f => exact m.base _ (.comp q f)
  exact (Bare.valid_wo C.head _).mpr (T.universal (C:=C) e (g C) (t.transfer _))

#print axioms auxiliary
end Spec
end GapStudy.GapNext.Iterate
