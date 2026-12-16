import ZThree.AcrossSeat
import PanelRow.Label

/-! The first usable row in the reread A-seat and the strict
domain estimates for every nonfinal centre. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

open Terms
variable {B : Space D} {ψ : Query} {δ γ : Obj D}

namespace Climb
variable (p : Climb t v G θ ψ c d s i₀ j₀ δ γ g)
include p

theorem source (a : ASeat A (sheet d) i₀ j₀ n x₀)
    (h : Paint t v s) : v.position δ := by
  have l : Arith.Moves.on A (sheet s) i₀ := by
    erw [p.code];exact a.reading.shifted.firstEdge.left
  exact p.base ▸ h.selected _ l

theorem anchor (a : ASeat A (sheet d) i₀ j₀ n x₀) (h : Paint t v s) :
    ExtendsAt v G θ ψ δ δ (ordinal K) (Branch.trim δ g) :=
  p.reach.steps p.critical (.inl rfl) (p.source a h)

theorem flight (a : ASeat A (sheet d) i₀ j₀ n x₀) :
    Flight A (sheet s) x₀ n := by
  erw [p.code];exact a.flight

theorem operated (a : ASeat A (sheet d) i₀ j₀ n x₀) (h : Paint t v s) :
    Usable t v G θ ψ s (laterRow A (sheet s) x₀ 0) (ordinal K) (Branch.trim δ g) ∧
    exitSlot t s (laterRow A (sheet s) x₀ 0)=tag D 1 := by
  have e : Stair A (sheet s) i₀ j₀ n x₀ := by erw [p.code];exact a.reading.shifted
  have k : Arith.Moves.slot A (sheet s) j₀=1 := by
    erw [p.code]
    exact (a.reading.old a.stair.firstEdge.right (a.stair.less a.live.1.stem)).1.trans a.one
  have q : exitSlot t s (laterRow A (sheet s) x₀ 0)=tag D 1 := by
    unfold exitSlot
    erw [e.beginAt.piv,k];rfl
  refine ⟨⟨⟨(p.flight a).base,?_,?_⟩,?_⟩,q⟩
  · intro x y z l
    obtain ⟨rfl,rfl,rfl⟩ := e.only h.base.live.1.stem l
    erw [e.beginAt.piv,p.stop,p.base,p.first]
    exact .inr ⟨rfl,rfl⟩
  · intro x y z l m
    obtain ⟨_,rfl,_⟩ := e.only h.base.live.1.stem l
    exact ((pos_one A).ne' (k.symm.trans m)).elim
  erw [q,e.beginAt.left,e.beginAt.piv,p.base,p.first]
  exact (p.anchor a h).2 _ (tag_mem _ _)

theorem short (a : ASeat A (sheet d) i₀ j₀ n x₀) (l : m < n) :
    before (pos s (center A (laterRow A (sheet s) x₀ m))) γ := by
  erw [p.code,a.reading.line_eq]
  exact (p.earlier _ (a.stair.central _ l.le).right
    (a.stair.earlier a.live.1.stem l)).1

end Climb
#print axioms Climb.operated
end GapStudy.ThreeSort.Local.Obj.Lab
