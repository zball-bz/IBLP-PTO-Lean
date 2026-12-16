import ZThree.ProjectedGraph

/-! At a cold exit the requested label is taken. At a hot exit
the old position is kept with the new bounded pending graph. -/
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

structure Projection (t : History.TrueArithmetic M) (v : Generic W K P) (s : Obj D)
    (k : M.N) (w : Obj D) (N : M.N) (z : Obj D) : Prop where
  code : sheet z=N
  sub : Fold t w z
  paint : Paint t v z
  present : W.has z
  cold : ¬hot (digits D t) (sheet s) (tip (digits D t) (sheet s)) →
    pos z (tip (digits D t) N)=pos s (tip (digits D t) (sheet s))
  warm : hot (digits D t) (sheet s) (tip (digits D t) (sheet s)) →
    J z (tip (digits D t) N)=
      trim (pos w (side (digits D t) k (tip (digits D t) (sheet s))
        (width (digits D t) k (sheet s) (sheet w) (tip (digits D t) (sheet s))+1)))
        (J s (tip (digits D t) (sheet s)))

theorem Backing.obtain_reply [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Backing t v d s k u w N) (H : Gauge W K P G) : ∃ z, Projection t v s k w N z := by
  have b := p.old.exit
  have m := p.old.present
  have a := p.new.step.canonical
  by_cases h : hot A (sheet s) I
  · have o := p.old.numeric
    have y := (o.sideBefore p.act p.atCut (p.old_hot h) (add_le_add_left (p.pad_le h) 1)).1
    have f := p.new.smaller.endAt
    have j := Scope.lower m (b.base.pos_lt y)
    have x := Scope.lower m (b.base.pos_lt f)
    have e := Scope.lower p.present (p.paint.base.map_lt p.fold.numeric.last h)
    obtain ⟨z,t,r,s',k⟩ := material H m b x (trim_mem j e) p.new.smaller a
      (p.correct_label h) (b.selected _ f) (p.safe H h)
    exact ⟨z,r.code,k,s',t,fun e => (e h).elim,fun _ => r.link (p.hot_tip.mpr h)⟩
  have y := p.paint.base.pos_lt p.fold.numeric.last
  have n := mt p.hot_tip.mp h
  obtain ⟨z,t,r,s',k⟩ := material H m b (Scope.lower p.present y)
    H.numbers.zero p.new.smaller a (p.shifted_label h)
    (p.paint.selected _ p.fold.numeric.last) (fun l => (n l).elim)
  exact ⟨z,r.code,k,s',t,fun _ => r.label,fun e => (h e).elim⟩

#print axioms Backing.obtain_reply
end GapStudy.ThreeSort.Local.Obj.Lab
