import ZThree.ProjectedRun

/-! The closure source changes at a pruned hot endpoint. Its
whole old composite is still obtained at the projected tip. All
real inserted columns therefore survive the smaller pending map.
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
namespace Backing
variable (p : Backing t v d s k u w N)
include p

theorem distance (h : hot A (sheet s) I) : U=midLen A k (sheet d) (sheet w) Y := by
  erw [width_hot h]
  unfold midLen mid Arith.Moves.q
  erw [p.fold.numeric.raw]

theorem span (h : hot A (sheet s) I) (a : base A k ≤ Y) :
    U=width A k (sheet d) (sheet w) I :=
  (p.distance h).trans (p.old.numeric.rayWidth (p.reaches h) a).2.symm

theorem low (h : hot A (sheet s) I) (a : Y < base A k) : U=0 := by
  have r := (p.reaches h).info p.old.numeric.src.1
  exact (p.distance h).trans (p.old.numeric.narrow r.1 r.2.1 a)

variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem final_ray (H : Gauge W K P G) (h : hot A (sheet s) I) :
    rayAt w (rho A N (tip A N)) (tip A N)=rayAt s Y I := by
  have r := p.reaches h
  erw [p.new_dest h,p.last,(p.fold.pending h).2]
  rcases lt_or_ge Y (base A k) with l|l
  · erw [p.low h l,add_zero,p.old.numeric.gate.old l]
    exact p.old.fixed_graph H r l
  erw [p.distance h]
  exact p.old.carry_last H r l

theorem shortened (h : hot A (sheet s) I)
    (H : Gauge W K P G) (l : 0 < n) (m : n ≤ U) :
    At (J s I) (pos w (side A k I n)) (pos w (F I+n)) ∧
    trim (pos w (side A k I n)) (J s I)=trim (pos w (side A k I n)) (J d I) := by
  have a : base A k ≤ Y := le_of_not_gt fun b => l.not_ge (m.trans_eq (p.low h b))
  have c := p.old.column (H:=H) (p.reaches h) a l (m.trans_eq (p.distance h))
  erw [←(p.fold.pending h).2] at c
  have y := ((p.old.columns _ p.act p.atCut (p.old_hot h) n (m.trans (p.depth_le h))).1 l).2.2
  have e := p.paint.base.live.1.link _ p.fold.numeric.last h
  have f := p.paint.base.outputs e.stack
  have g := (p.old.entry.relay _ p.act (p.old_hot h)).toSegment
  have z := (p.paint.relay _ p.fold.numeric.last h).toSegment
  have q := f.pull g (p.fold.pending h).1 c y
  exact ⟨q,(z.no_change g (p.fold.pending h).1 q).2⟩

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem last_graph (h : hot A (sheet s) I) :
    J w (tip A N)=trim (pos w (side A k I (U+1))) (J d I) := by
  have q := p.dest_hot h
  erw [p.last] at q ⊢
  exact ((p.old.columns _ p.act p.atCut (p.old_hot h) U (p.depth_le h)).2 q).2

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem origin (h : hot A (sheet s) I) : Arith.Moves.e A (sheet w) (tip A N)=side A k I (U+1) := by
  erw [p.last]
  exact p.old.numeric.center p.atCut (p.old.numeric.src.1.stem.bounded _ p.act) (p.pad_le h)

theorem safe (H : Gauge W K P G) (h : hot A (sheet s) I) :
    SafeTail t w N (trim (pos w (side A k I (U+1))) (J s I)) := by
  intro h'
  have b := (p.new.smaller.tail.pending h').2
  have y := p.old.exit.base.outputs b
  erw [p.last_graph h] at y
  have d := p.paint.base.live.1.link _ p.fold.numeric.last h
  have z := p.paint.base.outputs d.stack
  erw [←p.final_ray H h] at z
  erw [p.origin h]
  exact ⟨(p.paint.relay _ p.fold.numeric.last h).toSegment.cut _,
    by erw [p.last_graph h];exact trim_mono _ (p.fold.pending h).1,
    z.shrink (p.old.entry.relay _ p.act (p.old_hot h)).toSegment (p.fold.pending h).1 y⟩

end Backing
#print axioms Backing.safe
#print axioms Backing.shortened
end GapStudy.ThreeSort.Local.Obj.Lab
