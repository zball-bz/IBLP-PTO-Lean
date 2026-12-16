import GapNext.IteratePlaced

/-! Restriction of arbitrary first-order formulas to the members of one set. The extra slot stays outside the finite assignment. -/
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

abbrev carrier (V : ℕ → U → U → Prop) (b : U) := {x // Mem V x b}
def thin (V : ℕ → U → U → Prop) (b : U) (i : ℕ) (x y : carrier V b) :=
  V i x.val y.val

def patch (k : ℕ) : Formula → Formula
  | .eq x y => .eq x y
  | .rel r x y => .rel r x y
  | .neg p => (patch k p).neg
  | .and p q => (patch k p).and (patch k q)
  | .ex i p => .ex i ((bel i k).and (patch k p))
  | _ => .eq 0 0

theorem first (k : ℕ) (φ : Formula) : (patch k φ).firstOrder := by
  induction φ <;> simp_all [patch,bel,firstOrder]

theorem meaning (p : φ.firstOrder) (v : width φ≤k) (e : σ k=b)
    {τ : ℕ → carrier V b} {ξ : ℕ → carrier V b → Prop}
    (d : ∀ i, i<width φ → σ i=(τ i).val) :
    (patch k φ).Real V (fun _ => True) σ η ↔
      φ.Real (thin V b) (fun _ => True) τ ξ := by
  induction φ generalizing σ τ with
  | eq x y =>
    rw [patch,Real,Real,d x (by simp [width]),d y (by simp [width])]
    exact Subtype.val_inj
  | rel r x y =>
    rw [patch,Real,Real,d x (by simp [width]),d y (by simp [width])]
    rfl
  | mem | exSet => exact p.elim
  | neg _ ih => exact not_congr (ih p v e d)
  | and _ _ l r =>
    exact and_congr (l p.1 ((le_max_left ..).trans v) e fun _ h => d _ (h.trans_le (le_max_left ..)))
      (r p.2 ((le_max_right ..).trans v) e fun _ h => d _ (h.trans_le (le_max_right ..)))
  | ex x q ih =>
    have f : x<k := (le_max_left _ _).trans v
    have a (u : carrier V b) (i) (l : i<width q) :
        update σ x u.val i=(update τ x u i).val := by
      by_cases t : i=x
      · subst i;simp
      rw [update_of_ne t,update_of_ne t,d _ (l.trans_le (le_max_right ..))]
    have m (u : carrier V b) := ih p ((le_max_right ..).trans v)
      ((update_of_ne f.ne' u.val σ).trans e) (a u)
    simp only [patch,Real,bel,update_self,update_of_ne f.ne',e]
    constructor
    · rintro ⟨u,d,h⟩
      exact ⟨⟨u,d⟩,(m ⟨u,d⟩).mp h⟩
    rintro ⟨u,h⟩
    exact ⟨u.val,u.property,(m u).mpr h⟩

#print axioms meaning
end Narrow
end GapStudy.GapNext.Iterate
