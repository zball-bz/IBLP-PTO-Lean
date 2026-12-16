import ZThree.LiftQuery

/-! The numerical shadow of the projected trace. The projected
terminal family goes either to its first point or to its old
last point. In either case all earlier families are unchanged.
-/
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
variable {N : (digits D t).N}
local notation "I" => tip A (sheet s)
local notation "F" => Arith.Moves.φ A k
local notation "U" => width A k (sheet s) (sheet w) I
local notation "Y" => rho A (sheet s) I


structure Backing (t : History.TrueArithmetic M) (v : Generic W K P)
    (d s : Obj D) (k : M.N) (u w : Obj D) (n : M.N) : Prop where
  old : Travel t v d k w
  fold : Fold t d s
  paint : Paint t v s
  present : W.has s
  new : Projected (digits D t) k (sheet s) (sheet w) (sheet u) n

namespace Backing
variable (p : Backing t v d s k u w N)
include p

theorem act : Arith.Moves.on A (sheet d) I := p.fold.numeric.endAt

theorem atCut : Arith.Moves.P A k ≤ I :=
  p.fold.numeric.bounds _ p.new.step.reply.gate.cut

theorem hot_tip : hot A N (tip A N) ↔ hot A (sheet s) I :=
  p.new.step.reply.tipHot

theorem last : tip A N=F I+U := p.new.endAt

theorem bound : F I ≤ tip A N := le_self_add.trans_eq p.last.symm

theorem head_le : Arith.Moves.φ A k (Arith.Moves.P A k) ≤ tip A N :=
  (p.old.numeric.gate.mono p.old.numeric.gate.cut p.act p.atCut).trans p.bound

theorem old_hot (h : hot A (sheet s) I) : hot A (sheet d) I :=
  (p.fold.numeric.tail.pending h).1

theorem dest_hot (h : hot A (sheet s) I) : hot A (sheet w) (tip A N) :=
  (p.new.smaller.tail.pending (p.hot_tip.mpr h)).1

theorem reaches (h : hot A (sheet s) I) : Ray A (sheet d) Y Y I :=
  (p.fold.numeric.tail.pending h).2

theorem new_dest (h : hot A (sheet s) I) : rho A N (tip A N)=F Y :=
  p.new.step.reply.tipRho h

theorem depth_le (h : hot A (sheet s) I) : U ≤ width A k (sheet d) (sheet w) I :=
  (p.fold.numeric.newDest p.old.numeric h).2.elim
    (fun q => q.trans_le (zero_bound _ _)) Eq.le

theorem pad_le (h : hot A (sheet s) I) : U ≤ len A (pad A k I) :=
  (p.depth_le h).trans (p.old.numeric.track.distance p.act p.atCut)

theorem correct_label (h : hot A (sheet s) I) :
    CanChange t w N (pos w (tip A N)) := by
  have b := p.new.smaller.tail.change.active (p.hot_tip.mpr h)
  exact .inl ⟨b.1,b.2,rfl⟩

theorem cold_formula (h : ¬hot A (sheet s) I) : tip A N=F I := by
  erw [p.last,width_cold h,add_zero]

theorem shifted_label (h : ¬hot A (sheet s) I) :
    CanChange t w N (pos s I) := by
  have x := p.old.numeric.track.icon p.act
  have y := p.new.step.reply.track.icon p.fold.numeric.last
  have u := mt p.hot_tip.mp h
  have v := p.fold.last
  unfold CanChange at v ⊢
  dsimp only at v ⊢
  erw [p.cold_formula h] at u ⊢
  erw [x.slot,y.slot,x.start,y.start,p.old.points _ p.act]
  rcases v with e|e|e
  · exact .inl e
  · exact .inr (.inl ⟨e.1,e.2.1,u,e.2.2.2⟩)
  exact .inr (.inr ⟨e.1,e.2.1,e.2.2.1,u,e.2.2.2.2⟩)

end Backing
#print axioms Backing.shifted_label
end GapStudy.ThreeSort.Local.Obj.Lab
