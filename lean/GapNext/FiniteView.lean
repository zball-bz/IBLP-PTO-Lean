import GapNext.FiniteRules

/-! Extend an assignment by one coordinate over a fixed fragment. All finite formula depths use the same four operations on coded maps. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables
variable {W : Type} {T : ℕ → W → W → Prop}

structure Fragment (V : ℕ → U → U → Prop) (b : U) (T : ℕ → W → W → Prop) where
  emb : W ↪ U
  faithful : ∀ x y, Mem T x y ↔ Mem V (emb x) (emb y)
  within : ∀ x, Mem V (emb x) b
  all : ∀ z, Mem V z b → ∃ x, emb x=z

namespace Fragment
variable (F : Fragment V b T)
def Ctx (a : U) (σ : ℕ → U → W) := Context V a b (fun i => F.emb ∘ σ i)

variable [Nonempty W]
noncomputable section
open Classical

def back (y : U) : W :=
  if m : Mem V y b then (F.all y m).choose else Classical.arbitrary W

theorem right (m : Mem V y b) : F.emb (F.back y)=y := by
  rw [back,dif_pos m]
  exact (F.all y m).choose_spec

theorem left (w : W) : F.back (F.emb w) = w := F.emb.injective (F.right (F.within w))

def unpair (V : ℕ → U → U → Prop) (x : U) : U × U :=
  if h : ∃ z : U × U, Graph.Pair V x z.1 z.2 then h.choose else (x,x)

theorem coordinates (m : Graph.Pair V z x y) : unpair V z = (x,y) := by
  have h : ∃ z' : U × U, Graph.Pair V z z'.1 z'.2 := ⟨(x,y),m⟩
  rw [unpair,dif_pos h]
  exact Prod.ext (h.choose_spec.injective m).1 (h.choose_spec.injective m).2

def bind (σ : ℕ → U → W) (i : ℕ) (j : ℕ) (z : U) :=
  update (fun t => σ t (unpair V z).1) i (F.back (unpair V z).2) j

variable {σ : ℕ → U → W}
theorem bound {y' : W} (p : Graph.Pair V z x (F.emb y')) (i : ℕ) :
    (fun j => F.bind σ i j z)=update (fun j => σ j x) i y' := by
  simp only [bind,coordinates p,F.left]

theorem lift (A : Algebra V) (c : F.Ctx a σ) (i : ℕ) (q : Cross V a b d) :
    F.Ctx d (F.bind σ i) := by
  constructor
  · intro j z l
    obtain ⟨x,u,y,v,r⟩ := (q z).mp l
    obtain ⟨w,rfl⟩ := F.all _ v
    exact F.within _
  intro j
  by_cases t : j=i
  · subst j
    obtain ⟨g,h⟩ := A.last a b
    refine ⟨g,?_⟩
    intro z m w l
    obtain ⟨x,u,y,v,r⟩ := (q z).mp m
    rw [h _ u _ v _ r _ l,Function.comp_apply,bind,update_self,coordinates r]
    simp only [F.right v]
  obtain ⟨f,h⟩ := c.coded j
  obtain ⟨g,r⟩ := A.push a b f
  refine ⟨g,?_⟩
  intro z m w l
  obtain ⟨x,u,y,v,p⟩ := (q z).mp m
  rw [r _ u _ v _ p _ l,h _ u _ l,Function.comp_apply,Function.comp_apply,bind,
    update_of_ne t,coordinates p]
end
#print axioms lift
end Fragment
end Tables
end GapStudy.GapNext.Ceiling
