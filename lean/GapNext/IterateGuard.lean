import GapNext.IterateRestrict

/-! A universal finite assignment block makes the restriction independent of every outer parameter save its bound. -/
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

def cover (k : ℕ) (p : Formula) : ℕ → Formula
  | 0 => patch k p
  | n+1 => Formula.all n ((bel n k).imp (cover k p n))

theorem cover_first (k n : ℕ) (φ : Formula) : (cover k φ n).firstOrder := by
  induction n with
  | zero => exact first _ _
  | succ n ih => exact ⟨trivial,ih⟩

theorem forward (p : φ.firstOrder) (v : width φ≤k) (e : σ k=b)
    (τ : ℕ → carrier V b) (ξ : ℕ → carrier V b → Prop) (l : i≤k)
    (d : ∀ j, i≤j → j<width φ → σ j=(τ j).val)
    (h : (cover k φ i).Real V (fun _ => True) σ η) :
    φ.Real (thin V b) (fun _ => True) τ ξ := by
  induction i generalizing σ with
  | zero => exact (meaning p v e (fun j => d j (Nat.zero_le _))).mp h
  | succ i ih =>
    have n : i<k := l
    rw [cover,real_all] at h
    have g := h (τ i).val
    rw [real_imp] at g
    refine ih ((update_of_ne n.ne' (τ i).val σ).trans e) n.le ?_ (g ?_)
    · intro j a b
      rcases a.eq_or_lt with rfl|s
      · exact update_self ..
      exact (update_of_ne s.ne' _ _).trans (d j s b)
    simp only [bel,Real,update_self,update_of_ne n.ne',e]
    exact (τ i).property

theorem backward (p : φ.firstOrder) (v : width φ≤k) (e : σ k=b)
    (τ : ℕ → carrier V b) (l : i≤k)
    (d : ∀ j, i≤j → j<width φ → σ j=(τ j).val)
    (h : Valid (thin V b) (fun _ => True) φ) :
    (cover k φ i).Real V (fun _ => True) σ η := by
  induction i generalizing σ τ with
  | zero =>
    exact (meaning p v e (fun j => d j (Nat.zero_le _))).mpr
      (h τ (fun _ _ => False) (fun _ => trivial))
  | succ i ih =>
    have n : i<k := l
    rw [cover,real_all]
    intro x
    rw [real_imp]
    simp only [bel,Real,update_self,update_of_ne n.ne',e]
    intro u
    refine ih ((update_of_ne n.ne' x σ).trans e) (update τ i ⟨x,u⟩) n.le ?_
    intro j a f
    rcases a.eq_or_lt with rfl|s
    · rw [update_self,update_self]
    rw [update_of_ne s.ne',update_of_ne s.ne',d _ s f]

theorem covers (p : φ.firstOrder) (v : width φ≤k) (e : σ k=b)
    (h : Nonempty (carrier V b)) :
    (cover k φ k).Real V (fun _ => True) σ η ↔ Valid (thin V b) (fun _ => True) φ :=
  ⟨fun g τ ξ _ => forward p v e τ ξ le_rfl (fun _ _ _ => by omega) g,
    backward p v e (fun _ => Classical.choice h) le_rfl (fun _ _ _ => by omega)⟩

#print axioms covers
end Narrow
end GapStudy.GapNext.Iterate
