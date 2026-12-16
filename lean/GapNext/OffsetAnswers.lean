import GapNext.OffsetBuild

/-! The finite query answers are themselves bounded definitions. This permits the append argument to encode all requested bits by one number. -/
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


open Checker
variable (R : Raw C.outside) (S : Schema) (F : C.Obj) {i' : X → Num V}

theorem diagram_def (i : Term Γ (fun x => (i' x).val)) :
    Def V Γ (fun x => diagram S R C.view (C.lookup F) (i' x)) := by
  refine Def.or (Weak.exNum C.head ?_) (Def.or (C.some_node S ?_) (C.some_node S ?_))
  · intro Y Δ π m a h
    refine Weak.exNum C.head ?_
    intro Z Θ ρ t b f
    have u : C.Index Θ (a ∘ ρ) := Eval.number _ (t.term h)
    have v : C.Index Θ b := Eval.number _ f
    exact (Eval.num_eq (H:=C.head) (C.eq_calc R u v)
      (Eval.number C.head ((m.trans t).term i))).and
      (C.equal (C.read_def (f':=fun _ => F) (.const _) u)
        (C.read_def (f':=fun _ => F) (.const _) v))
  · intro p _
    refine Weak.exNum C.head ?_
    intro Y Δ π m a h
    refine Weak.exNum C.head ?_
    intro Z Θ ρ t b f
    have u : C.Index Θ (a ∘ ρ) := Eval.number _ (t.term h)
    have v : C.Index Θ b := Eval.number _ f
    exact (Eval.num_eq (H:=C.head) (C.rel_calc R u v (sym p))
      (Eval.number C.head ((m.trans t).term i))).and
      (C.atom (C.read_def (f':=fun _ => F) (.const _) u)
        (C.read_def (f':=fun _ => F) (.const _) v) (sym p))
  intro p e
  refine Weak.exNum C.head ?_
  intro Y Δ π m a h
  have u : C.Index Δ a := Eval.number _ h
  exact (Eval.num_eq (H:=C.head) (C.loc_calc R S p u) (Eval.number C.head (m.term i))).and
    (C.evaluate p (S.closed p e).1 (σ:=fun v => C.lookup F ∘ coord R (a v))
      (fun k => C.read_def (f':=fun _ => F) (.const _) (C.coord_calc R u k)))

theorem prefix_def :
    Def V {BoundedDef.nat} (fun n => Checker.Prefix R n (diagram S R C.view (C.lookup F))) := by
  refine Weak.exNum C.head ?_
  intro Y Δ π m a h
  refine C.every ?_
  intro Z Θ ρ t b f
  have i : C.Index Θ (a ∘ ρ) := Eval.number _ (t.term h)
  have j : C.Index Θ b := Eval.number _ f
  have k : Term Θ (fun v => (π (ρ v)).val) := (m.trans t).term (.inl rfl)
  exact (Joint.tests C.head lessIndex f k).imp ((C.bit_read R i j).iff (C.diagram_def R S F f))

theorem coded (m : Num V) : Checker.Prefix R m (diagram S R C.view (C.lookup F)) := by
  classical
  let p := diagram S R C.view (C.lookup F)
  have A := C.arithmetic R
  apply C.induction R (C.prefix_def R S F) ⟨R.zero,fun i h => (A.zero i h).elim⟩ _ m
  rintro i ⟨b,l⟩
  let d := if p i then R.S R.zero else R.zero
  obtain ⟨v,w,q⟩ := R.append b i d
  refine ⟨v,?_⟩
  intro j e
  rcases (C.successor_case R _ _).mp e with f|rfl
  · rw [bits,q j f]
    exact l j f
  rw [bits,w]
  change d=R.S R.zero ↔ p _
  unfold d
  split
  next h => exact iff_of_true rfl h
  next h =>
    exact iff_of_false (A.nz _).symm h

#print axioms coded
end Port
end GapStudy.GapNext.Offset
