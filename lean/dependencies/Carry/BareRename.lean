/-
Some proof steps adapted from Gap/HeadTest and Gap/BoundedDef in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareCollection

/-! A uniform relocation that makes the search set the single
bound of all quantifiers. All terms are individual variable slots. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Parse
namespace Syntax
variable {φ : Formula} {f : ℕ → ℕ} {b : ℕ}
    {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop} {σ : ℕ → U}

def over (f : ℕ → ℕ) (b : ℕ) : Formula → Formula
  | .eq i j => .eq (f i) (f j)
  | .rel _ i j => bel (f i) (f j)
  | .neg q => .neg (over f b q)
  | .and q r => .and (over f b q) (over f b r)
  | .ex i q => Thin.bounded b 1 (over (update f i b) (b+1) q)
  | _ => .eq 1 1

theorem small (f : ℕ → ℕ) (v : 1<b) (m : Matrix false φ) : Matrix true (over f b φ) := by
  induction φ generalizing f b with
  | eq | mem | exSet => exact .eq _ _
  | rel => exact .mem _ _
  | neg _ ih =>
    cases m with
    | neg k => exact .neg (ih f v k)
  | and _ _ ih jh =>
    cases m with
    | both l k => exact .both (ih f v l) (jh f v k)
  | ex x p ih =>
    apply Matrix.bd _ _ v.ne'
    apply ih _ (by omega)
    cases m with
    | exists' _ _ m => exact m
    | bd _ _ _ u => exact .both (.mem _ _) u

theorem more {τ : ℕ → Inside V p} (m : 1<b) (l : ∀ i, f i < b) (a : σ 1=p)
    (h : ∀ i, σ (f i)=(τ i).val) (j : ℕ) (x : Inside V p) :
    (∀ i, update f j b i < b+1) ∧ (update σ b x.val) 1 = p ∧
    ∀ i, (update σ b x.val) (update f j b i) = (update τ j x i).val := by
  refine ⟨fun i => ?_,by rw [update_of_ne m.ne,a],fun i => ?_⟩
  · by_cases e : i=j
    · simp [e]
    rw [update_of_ne e]
    exact (l i).trans (by omega)
  by_cases e : i=j
  · simp [e]
  rw [update_of_ne e,update_of_ne e,update_of_ne (l i).ne,h]

theorem read {τ : ℕ → Inside V p} (matrix : Matrix false φ)
    (m : 1<b) (l : ∀ i, f i < b) (a : σ 1=p) (h : ∀ i, σ (f i)=(τ i).val) :
    (over f b φ).Real V D σ ζ ↔ EdgeCode.Sat (inner V p) φ τ := by
  induction φ generalizing f b τ σ with
  | eq => simp only [over,Real,EdgeCode.Sat,h,Subtype.val_inj]
  | rel r i j =>
    cases matrix with
    | mem => simp only [over,bel,Real,EdgeCode.Sat,h,inner]
  | mem | exSet => cases matrix
  | neg _ ih =>
    cases matrix with
    | neg r => exact not_congr (ih r m l a h)
  | and _ _ ih jh =>
    cases matrix with
    | both r t => exact and_congr (ih r m l a h) (jh t m l a h)
  | ex j q ih =>
    have r : Matrix false q := by
      cases matrix with
      | exists' _ _ r => exact r
      | bd _ _ _ t => exact .both (.mem _ _) t
    have inst (x : Inside V p) := ih r (by omega : 1<b+1)
      (more m l a h j x).1 (more m l a h j x).2.1 (more m l a h j x).2.2
    rw [over,Thin.bounded,Real,EdgeCode.Sat,Real]
    constructor
    · rintro ⟨x,hx,t⟩
      simp only [bel,Real,update_self,update_of_ne m.ne,a] at hx
      exact ⟨⟨x,hx⟩,(inst ⟨x,hx⟩).mp t⟩
    rintro ⟨x,hx⟩
    exact ⟨x.val,by simpa only [bel,Real,Mem,update_self,update_of_ne m.ne,a] using x.property,
      (inst x).mpr hx⟩

theorem free_at (f : ℕ → ℕ) (l : ∀ i, f i < b) (m : 1<b) {i : ℕ}
    (k : (over f b φ).free false i) : i < b := by
  induction φ generalizing f b with
  | mem | exSet => simp [over,free] at k; omega
  | eq | rel =>
    simp only [over,bel,free,true_and] at k
    rcases k with rfl|rfl <;> apply l
  | neg _ ih => exact ih f l m k
  | and _ _ ih jh => exact k.elim (ih f l m) (jh f l m)
  | ex j q ih =>
    simp only [over,Thin.bounded,free,bel,true_and,forall_const] at k
    rcases k with ⟨e,(rfl|rfl)|h⟩
    · exact (e rfl).elim
    · exact m
    have h' : ∀ x, update f j b x < b+1 := by
      intro x
      by_cases a : x=j
      · simp [a]
      rw [update_of_ne a]; exact (l x).trans (by omega)
    have := ih _ h' (by omega) h
    have := e
    omega
end Syntax
#print axioms Syntax.read
end OmegaY.PTO.Gap.Thin.Bare.Reglue
