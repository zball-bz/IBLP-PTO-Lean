import ZThree.ReCutGraphs

/-! Paint the projected board. The old terminal label can be
raised only in the two permitted cases. If the final outgoing
edge survives, the checked composite is unchanged. -/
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

namespace ReCut
variable (f : ReCut t d s)
include f

theorem follows (p : Paint t v d) (a : edge A (sheet s) i₀ j₀) :
    Follows t s i₀ j₀ := by
  have e := p.sorted _ _ (f.num.step a)
  have k := f.num.bounds _ a.right
  unfold Follows at e ⊢
  erw [f.pos _ a.left (a.lt.trans_le k)]
  rcases k.eq_or_lt with rfl|l
  · rcases f.last with h|h|h
    · erw [h.1,h.2.2]
      exact e
    · obtain ⟨q,r,_,g⟩ := h
      exact ⟨fun _ => by erw [e.2 q];exact g,fun l => (l r).elim⟩
    obtain ⟨q,r,_,_,u⟩ := h
    exact ⟨fun _ => u.elim (fun d => d ▸ e.1 q) (trans (e.1 q)),fun l => (l r).elim⟩
  erw [f.pos _ a.right l,(f.num.common.before _ l).symm.slot a.right]
  exact e

theorem supplied (p : Paint t v d) (a : edge A (sheet s) i₀ j₀)
    (k : hot A (sheet s) i₀) :
    Held (Lab.pos s (Arith.Moves.e A (sheet s) i₀)) (Lab.pos s j₀) (J s i₀) := by
  have v := p.given _ _ (f.num.step a) (f.old_hot a.left k)
  erw [(f.previous a.left k p.base).1,f.maps _ a.left
    (a.lt.trans_le (f.num.bounds _ a.right)) k]
  exact (f.advance a.right).elim (fun e => e ▸ v) v.up

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem complete (H : Gauge W K P G) (p : Paint t v d) (q : Board t s)
    (w : W.has d) (h : W.has s)
    (e : SafeTail t d (sheet s) (J s (tip A (sheet s))))
    (l : v.position (Lab.pos s (tip A (sheet s)))) :
    Paint t v s ∧ Fold t d s := by
  have y := fun i (a : Arith.Moves.on A (sheet s) i) (k : hot A (sheet s) i) =>
    f.preserve_ray H p q w h e a k
  refine ⟨⟨q,?_,fun _ _ => f.follows p,?_,?_,fun _ _ => f.supplied p⟩,
    f.num,f.pos,f.maps,f.last,fun z => ⟨(e z).2.1,y _ f.num.last z⟩⟩
  · intro i m
    rcases (f.num.bounds i m).eq_or_lt with rfl|b
    · exact l
    erw [f.pos _ m b]
    exact p.selected _ (f.num.sub m)
  · intro i m k
    have a := f.old_ray p.base m k
    obtain ⟨j,u,b⟩ := f.safety e p m k
    obtain ⟨x,r⟩ := f.previous m k p.base
    erw [x,r,f.same_hot m k]
    exact restrict_pass (p.relay _ (f.num.sub m) (f.old_hot m k)) j u
      (b (p.maps H w a).2)
  intro i m k
  have a := f.old_ray p.base m k
  have z := a.info p.base.live.1
  erw [y _ m k,f.below z.1 (z.2.2.2.2.trans_le (f.num.bounds i m))]
  exact (p.total H w a).all

end ReCut
#print axioms ReCut.complete
end GapStudy.ThreeSort.Local.Obj.Lab
