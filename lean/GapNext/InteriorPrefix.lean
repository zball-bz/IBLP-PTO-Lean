import GapNext.InteriorSequence

/-! Downward absolute formulas include bounded matrices, marker literals, finite conjunctions and blocks of unbounded universal quantifiers. -/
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


namespace Fragment

inductive Downward : Formula → Prop
  | basic {p : Formula} : Matrix true p → Downward p
  | tag (i x y : ℕ) : Downward (.rel i x y)
  | absent (i x y : ℕ) : Downward (.neg (.rel i x y))
  | both {p q : Formula} : Downward p → Downward q → Downward (.and p q)
  | each (i : ℕ) {p : Formula} : Downward p → Downward (.all i p)

inductive Outer : Formula → Prop
  | inner {p : Formula} : Downward p → Outer p
  | both {p q : Formula} : Outer p → Outer q → Outer (.and p q)
  | witness (i : ℕ) {p : Formula} : Outer p → Outer (.ex i p)

theorem Downward.first {p : Formula} (e : Downward p) : p.firstOrder := by
  induction e with
  | basic m => exact m.first
  | tag | absent => trivial
  | both _ _ a b => exact ⟨a,b⟩
  | each _ _ t => exact t

theorem Outer.first {p : Formula} (e : Outer p) : p.firstOrder := by
  induction e with
  | inner h => exact h.first
  | both _ _ a b => exact ⟨a,b⟩
  | witness _ _ t => exact t

theorem Downward.pull (C : Region V d₀)
    {p : Formula} (e : Downward p)
    (σ : ℕ → C.Obj) (η : ℕ → U → Prop) (ζ : ℕ → C.Obj → Prop)
    (h : p.Real V (fun _ => True) (C.baseMap ∘ σ) η) :
    p.Real C.rel (fun _ => True) σ ζ := by
  induction e generalizing σ with
  | basic m => exact (m.absolute C.baseMap (fun _ _ => Iff.rfl) C.passage.down
      (fun _ => rfl)).mpr h
  | tag | absent => exact h
  | both _ _ l r => exact ⟨l _ h.1,r _ h.2⟩
  | each i a ih =>
    rw [real_all] at h ⊢
    intro x
    refine ih _ ?_
    rw [comp_update]
    exact h _

theorem Downward.reduce (C : Region V d₀)
    {p : Formula} (e : Downward p)
    {τ : ℕ → U} {η : ℕ → U → Prop} {σ : ℕ → C.Obj} {ζ : ℕ → C.Obj → Prop}
    (h : p.Real V (fun _ => True) τ η)
    (d : ∀ i, p.free false i → τ i=(σ i).val) :
    p.Real C.rel (fun _ => True) σ ζ :=
  e.pull C σ η ζ ((Ren.identity p).transfer d (fun _ _ => rfl) |>.mp h)

#print axioms Downward.reduce
end Fragment
end GapStudy.GapNext.Offset
