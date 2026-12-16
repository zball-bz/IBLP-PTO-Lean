import GapNext.IterateProof

/-! The inner certificate is available at every higher open cut. Its old part is exactly the original head, so it supplies all head schemas at once. -/
namespace GapStudy.GapNext.Iterate
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling

namespace Narrow
variable {V : ℕ → U → U → Prop} {b : U}
  {σ : ℕ → U} {η : ℕ → U → Prop} {φ : Formula} {i k : ℕ}

variable {W : ℕ → X → X → Prop}

theorem stable (p : φ.firstOrder) (e : U ≃ X) (h : ∀ r x y, V r x y ↔ W r (e x) (e y))
    {ξ : ℕ → X → Prop} :
    φ.Real V (fun _ => True) σ η ↔ φ.Real W (fun _ => True) (e ∘ σ) ξ := by
  induction φ generalizing σ with
  | eq => exact e.injective.eq_iff.symm
  | rel _ _ _ => exact h _ _ _
  | mem | exSet => exact p.elim
  | neg _ ih => exact not_congr (ih p)
  | and _ _ l r => exact and_congr (l p.1) (r p.2)
  | ex i p ih =>
    rw [Real,Real,←e.exists_congr_right]
    exact exists_congr fun x => by rw [ih ‹_›,comp_update]

def identify (C : SetCut V) : C.Obj ≃ carrier V C.carrier where
  toFun x := ⟨x.val,C.in_cut x⟩
  invFun x := ⟨x.val,(C.covered _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem present (C : SetCut V) : Certificate V C.carrier := by
  letI : Nonempty C.Obj := ⟨C.om⟩
  refine ⟨fun _ e => (C.covered _).mp (C.old e),?_⟩
  intro p m σ η _
  have v := stable (V:=C.rel) (W:=thin V C.carrier) (σ:=(identify C).symm ∘ σ)
    (η:=fun _ _ => False) (ξ:=η) (Tables.pure m) (identify C) (fun _ _ _ => Iff.rfl)
  rw [← comp_assoc,Equiv.self_comp_symm,id_comp] at v
  exact v.mp (Tables.of_cut C.cut_model _ m _ _ (fun _ => trivial))

theorem supplied {n : ℕ} (M : Ground V) (e : NoBound M.toHeadData (n+3)) :
    ∃ b, Certificate V b := by
  obtain ⟨C,_⟩ := set_cut M ((lower_model (n:=n+1) M e).restrict (by decide) (by omega))
  exact ⟨_,present C⟩

def innerHead (h : Certificate V b) : Old (thin V b) ≃ Old V where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,h.old _ x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem head (q : Nonempty (Old V)) (h : Certificate V b) : Head.Model (part V) := by
  obtain ⟨x⟩ := q
  letI : Nonempty (carrier V b) := ⟨⟨_,h.old _ x.property⟩⟩
  exact HeadClock.iso_head (innerHead h) (fun _ _ => Iff.rfl)
    (Tables.old_model h.small)

#print axioms supplied
#print axioms head
end Narrow
end GapStudy.GapNext.Iterate
