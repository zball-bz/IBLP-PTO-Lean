import YNext.HullRequest

/-! Simultaneous closure under any fixed finite collection of bounded
requests, including searches with the full recursion table as a
parameter. The output cut is an actual proper old ordinal. -/
namespace YNext.Inside.Hull
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullClosure (Cut label Resources)
open Clock (Stage mark Ord brim)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


def Closed (R : Request B) (δ : Gate B) :=
  ∀ x, x<asStage δ → ∀ y, y<asStage δ → R.ok x y δ

theorem joint {I : Type} [Fintype I] (R : I→Request B) (u : Gate B) :
    ∃ v, ∀ i, (R i).step u v := by
  suffices h : ∀ s : Finset I, ∃ v, ∀ i∈s, (R i).step u v by
    obtain ⟨v,l⟩ := h Finset.univ
    exact ⟨v,fun i => l _ (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨u,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨v,k⟩ := ih
    obtain ⟨w,p⟩ := (R a).total u
    refine ⟨max v w,?_⟩
    intro i h
    rcases Finset.mem_insert.mp h with rfl|l
    · exact (R i).step_mono u (le_max_right _ _) p
    exact (R i).step_mono u (le_max_left _ _) (k _ l)

theorem close_all {I : Type} [Fintype I] (R : I→Request B) (x : Stage B) :
    ∃ δ : Gate B, x<asStage δ ∧ ∀ i, Closed (R i) δ := by
  let Q := fun u v => ∀ i, (R i).step u v
  have w : Small B Q := by
    have a : Term {code B} (code B) := .inl rfl
    exact Def.finite B.H.height (p:=fun i (z : Gate B × Gate B) => (R i).step z.1 z.2)
      (fun i => (R i).step_def (u:=Prod.fst) (v:=Prod.snd) (a.fst _) (.snd _ _))
  obtain ⟨δ,h,k⟩ := close Q w (joint R) x
  refine ⟨_,h,?_⟩
  intro i a p b q
  obtain ⟨u,v,l,z,r⟩ := k (max a b) (max_lt p q)
  obtain ⟨u₁,u₂⟩ := max_lt_iff.mp l
  exact (R i).ok_mono a b z (r i a u₁ b u₂)

theorem one (R : Request B) (x : Stage B) : ∃ δ : Gate B, x<asStage δ ∧ Closed R δ := by
  obtain ⟨δ,l,p⟩ := close_all (fun _ : Unit => R) x
  exact ⟨δ,l,p ()⟩

#print axioms close_all
end
end YNext.Inside.Hull
