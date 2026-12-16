import GapNext.WitnessClean

/-! A failure of induction in the open cut supplies the required fixed theory and numerical interface. The ambient and restricted number sorts have precisely matching program tests. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace SetCut
variable {blocks : ℕ} (C : SetCut V blocks)


abbrev view := Clean.rel C.rel
abbrev outside := Eliminate.relation C.head
abbrev inside := Eliminate.relation C.core

variable {C}

theorem zero_map (R : Raw C.outside) (A : Raw C.inside) : C.nums R.zero=A.zero :=
  (A.zero_graph _ _).mp ((C.reads _ _ _).mpr ((R.zero_graph R.zero _).mpr rfl))

theorem step_map (R : Raw C.outside) (A : Raw C.inside) (i : Num V) :
    C.nums (R.S i)=A.S (C.nums i) :=
  (A.succ_graph _ _).mp ((C.reads _ _ _).mpr ((R.succ_graph _ _).mpr rfl))

def digits (C : SetCut V blocks) (i : Num V) : C.Obj := (C.nums i).val

variable {C : SetCut V} {D : Num C.rel → Prop}

theorem fixed (t : Transfer standard C.inside D) : Tables.Satisfies C.view Test.fixed := by
  intro p h
  rcases List.mem_cons.mp h with rfl|v
  · apply (Bare.valid_translation (Clean.head C.core) Numeric.sentence).mpr
    rw [Clean.reads]
    exact number_valid (D:=Reals C.rel) t Numeric.true_sentence
  have L := (RealGap.valid_cut C.core).mp (C.cut_model _ (.inr rfl))
  letI : Nonempty C.Obj := ⟨C.om⟩
  have u : ∀ p∈RealGap.cut, Valid C.view (fun _ => True) p :=
    RealGap.models_cut.mpr ⟨Clean.ground C.ground,Clean.layers C.core L⟩
  exact Tables.of_cut u _ v

theorem given (R : Raw C.outside) (A : Raw C.inside) (t : Transfer standard C.inside D)
    (e : Num V) (bad : ¬Induct (Reals C.rel) (Numeric.Edge A (C.nums e))) :
    Checker.Given Checker.task.schema R C.view C.digits e := by
  have r : Eliminate.relation (Clean.head C.core)=C.inside := Clean.reads C.core
  let B : Raw (Eliminate.relation (Clean.head C.core)) := r.symm ▸ A
  have eq : HEq B A := by unfold B; exact eqRec_heq _ _
  have a : B.zero=A.zero := by
    have m := (B.zero_graph B.zero B.zero).mpr rfl
    have k := congrArg (fun w : ℕ → Num C.rel → Num C.rel → Prop => w Raw.zeroIndex B.zero B.zero) r
    exact (A.zero_graph _ _).mp (k.mp m)
  have b (x : Num C.rel) : B.S x=A.S x := by
    have m := (B.succ_graph x _).mpr rfl
    have k := congrArg (fun w : ℕ → Num C.rel → Num C.rel → Prop => w Raw.succIndex x (B.S x)) r
    exact (A.succ_graph _ _).mp (k.mp m)
  refine ⟨fixed t,?_,?_,?_⟩
  · exact (Test.at_zero _ B).mpr
      (congrArg Subtype.val ((zero_map R A).trans a.symm))
  · intro i
    exact (Test.at_succ _ B (C.nums i)).mpr
      (congrArg Subtype.val ((step_map R A i).trans (b _).symm))
  apply (Test.at_fail _ B (C.nums e)).mpr
  have move {W T : ℕ → Num C.rel → Num C.rel → Prop} (u : Raw W) (v : Raw T)
      (l : W=T) (p : HEq u v) : Numeric.Edge u=Numeric.Edge v := by
    subst T
    rw [eq_of_heq p]
  exact (congrArg (fun E : Num C.rel → Num C.rel → Num C.rel → Prop =>
    ¬Induct (Reals C.rel) (E (C.nums e))) (move B A r eq)).mpr bad

#print axioms given
end SetCut
end GapStudy.GapNext.Ceiling
