import GapNext.FiniteFilterSyntax

/-! The closure of the old universe under available subsets and functional images is expressed by two sentences. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

namespace Tables.Syntax
variable {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}

def subsetAx : Formula :=
  .all 0 (.imp (tag 3 0) (.all 1 (.imp (bel 1 0) (.all 2 (.imp
    (.all 3 (.imp (bel 3 2) (bel 3 1))) (bel 2 0))))))

def total : Formula := .all 3 (.imp (bel 3 1)
  (Thin.bounded 4 0 (.all 5 (.imp (bel 5 0) (iffF (Graph.entry 2 3 5) (.eq 5 4))))))

def imageAx : Formula :=
  .all 0 (.imp (tag 3 0) (.all 1 (.imp (bel 1 0) (.all 2 (.imp total
    (Thin.bounded 6 0 (.all 7 (iffF (bel 7 6)
      (.and (bel 7 0) (Thin.bounded 8 1 (Graph.entry 2 8 7)))))))))))

def collectAx := subsetAx.and imageAx

theorem first_collect : collectAx.firstOrder := by
  simp [collectAx,subsetAx,imageAx,total,firstOrder,Formula.all,Formula.imp,iffF,bel,tag,
    Thin.bounded,Graph.entry_first]

theorem subset_real : subsetAx.Real V D σ ζ ↔
    ∀ b, V 3 b b → ∀ a, Mem V a b → ∀ x, PacketTower.Below V x a → Mem V x b := by
  simp (disch := decide) only [subsetAx,PacketTower.Below,real_all,real_imp,Real,tag,bel,Mem,
    update_self,update_of_ne]

theorem total_real : total.Real V D σ ζ ↔ Total V (σ 1) (σ 0) (σ 2) := by
  simp (disch := decide) only [total,Total,real_all,real_imp,Real,bel,Mem,Thin.bounded,real_iffF,
    Graph.entry_real,update_self,update_of_ne]

theorem image_real : imageAx.Real V D σ ζ ↔
    ∀ b, V 3 b b → ∀ a, Mem V a b → ∀ f, Total V a b f →
      ∃ d, Mem V d b ∧ ∀ y, Mem V y d ↔ Mem V y b ∧ ∃ x, Mem V x a ∧ Graph.Entry V f x y := by
  simp (disch := decide) only [imageAx,total_real,real_all,real_imp,Real,bel,Mem,tag,Thin.bounded,
    real_iffF,Graph.entry_real,update_self,update_of_ne]

theorem collect_real : collectAx.Real V D σ ζ ↔ Collect V := by
  rw [collectAx,Real,subset_real,image_real]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.subset,h.image⟩⟩

#print axioms collect_real
end Tables.Syntax
end GapStudy.GapNext.Ceiling
