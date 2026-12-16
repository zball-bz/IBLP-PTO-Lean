import GapNext.UniversalDominates

/-! The global two-block theory plus true arithmetic proves the well-ordering of the universal presentation. First work on the represented open cut, then pull the result through the unchanged old head. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}


namespace SetCut

theorem universal {C : SetCut V} (T : Transfer standard C.outside (fun _ => False)) :
    Bare.Holds C.head (Declared.ofFull Universal.witness) := by
  letI : Nonempty (Num C.rel) :=
    ⟨⟨_,(C.core.numbers _).mpr C.core.least.1.1.choose_spec.1⟩⟩
  have l := internal_truth T
  have m := model T
  have d : IsStrictTotalOrder ℕ (standard (indexOf Universal.program)) := by
    rw [Universal.program_iff Universal.S]
    exact Universal.strict _
  have t := Universal.controls m (fun A e p => reflects T A e p)
  apply C.back
  refine ⟨linearSubset l d (Descent.inside C.inside none),?_⟩
  intro P h q x _
  exact t P h (fun i ih => q i trivial (fun j _ b => ih j b)) x

end SetCut

noncomputable def extended := plus 2 ∪ ax '' numberTruth

theorem pure_extended {p : Formula} (e : p∈extended) : p.firstOrder := by
  rcases e with h|⟨q,_,rfl⟩
  · exact plus_pure h
  exact ax_pure q

theorem auxiliary : proves extended (Declared.ofFull Universal.witness) := by
  apply (Bare.proof_iff (fun _ h => pure_extended h) _).mpr
  intro U inst V h
  obtain ⟨M,a⟩ := (plus_models 2).mp (fun _ p => h _ (.inl p))
  obtain ⟨C,rfl⟩ := set_cut M a
  have m := Bare.Reglue.arithmetic C.head
  have t : ModelOf numberTruth C.outside (Reals V) := by
    refine ⟨m.existsSet,?_⟩
    intro p e
    cases e with
    | number v => exact (Bare.valid_translation C.head p).mp (h _ (.inr ⟨p,v,rfl⟩))
    | induction => exact m.base _ .induction
    | comp q f => exact m.base _ (.comp q f)
  exact (Bare.valid_wo C.head _).mpr (SetCut.universal (C:=C) (t.transfer _))

#print axioms SetCut.universal
#print axioms auxiliary
end GapStudy.GapNext.Ceiling
