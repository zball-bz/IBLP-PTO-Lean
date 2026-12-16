import GapNext.FiniteEval

/-! Single free inputs give subsets. A second coordinate gives an actual relation on the input set and the selected universe. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables.Fragment
variable {W : Type} {T : ℕ → W → W → Prop}
    {σ : ℕ → W} {ζ : ℕ → W → Prop} {φ : Formula}
    [Nonempty W] (F : Fragment V b T) (A : Algebra V)
noncomputable section

def vary (σ : ℕ → W) (i : ℕ) (x : U) := update σ 0 (F.back x) i

include A
theorem varies (e : PacketTower.Below V a b) (σ : ℕ → W) : F.Ctx a (F.vary σ) := by
  refine ⟨fun _ _ _ => F.within _,?_⟩
  intro i
  by_cases q : i=0
  · subst i
    obtain ⟨g,p⟩ := A.identity a b
    refine ⟨g,?_⟩
    intro x u y v
    rw [p _ u _ v,Function.comp_apply,vary,update_self,F.right (e _ u)]
  obtain ⟨g,p⟩ := A.const a b (F.emb (σ i))
  refine ⟨g,?_⟩
  intro x u y v
  rw [p _ u _ v,Function.comp_apply,vary,update_of_ne q]

theorem unary (e : PacketTower.Below V a b) (σ : ℕ → W) (ζ : ℕ → W → Prop)
    (m : Matrix false φ) :
    Filter V a (fun x => φ.Real T (fun _ => True) (update σ 0 (F.back x)) ζ) :=
  F.select A m ζ (F.varies A e σ)

theorem graph (e : PacketTower.Below V a b) (σ : ℕ → W) (ζ : ℕ → W → Prop)
    (m : Matrix false φ) :
    ∃ f, ∀ x, Mem V x a → ∀ y, Mem V y b →
      (Graph.Entry V f x y ↔ φ.Real T (fun _ => True)
        (update (update σ 0 (F.back x)) 1 (F.back y)) ζ) := by
  obtain ⟨d,q⟩ := A.cross a b
  obtain ⟨f,u⟩ := F.select A m ζ (F.lift A (F.varies A e σ) 1 q)
  have read {x y z} (h : Graph.Pair V z x y) :
      (fun i => F.bind (F.vary σ) 1 i z)=update (update σ 0 (F.back x)) 1 (F.back y) := by
    simp only [bind,coordinates h,vary]
  refine ⟨f,?_⟩
  intro x p y t
  constructor
  · rintro ⟨z,h,k⟩
    simpa only [read k] using ((u z).mp h).2
  intro h
  obtain ⟨z,hz,r⟩ := A.pair_mem q p t
  exact ⟨z,(u z).mpr ⟨hz,by simpa only [read r] using h⟩,r⟩

#print axioms graph
end
end Tables.Fragment
end GapStudy.GapNext.Ceiling
