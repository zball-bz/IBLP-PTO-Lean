import GapNext.OffsetAnswers

/-! A represented countermodel for a finite specification excludes a positive certificate on every internal numeral. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Port
variable (C : Port V)
variable {C} (T : Spec) {D : Num C.rel → Prop}
open Checker
theorem fixed (t : Transfer standard C.inside D) (h : Tables.Satisfies C.view T.list) :
    Tables.Satisfies C.view T.task.rules := by
  intro p u
  rcases List.mem_cons.mp u with rfl|v
  · apply (Bare.valid_translation (Clean.head C.core) Numeric.sentence).mpr
    rw [Clean.reads]
    exact number_valid (D:=Reals C.rel) t Numeric.true_sentence
  exact h _ v


theorem given (R : Raw C.outside) (A : Raw C.inside) (t : Transfer standard C.inside D)
    (rules : Tables.Satisfies C.view T.list)
    (e : Num V) (bad : ¬Induct (Reals C.rel) (Numeric.Edge A (C.nums e))) :
    Given T.task.schema R C.view C.digits e := by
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
  refine ⟨fixed T t rules,?_,?_,?_⟩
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
  have a := given T S R (internal_truth A) b i u
  exact T.unsat A S i ((C.reads _ _ _).mp h) (responds T S a)

#print axioms reflects
end Port
end GapStudy.GapNext.Offset
