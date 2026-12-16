import ZThree.ProjectedEarly

/-! At the changed terminal family, each new real vertex sees
the same value and the same whole initial map. Only the pending
edge retains a possibly smaller graph. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D}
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
variable {z' : Obj D}
namespace Projection
variable (a : Projection t v s k w N z') (p : Backing t v d s k u w N)
include a

include p
variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem final_column (H : Gauge W K P G) (h : hot A (sheet s) I)
    (j : n ≤ width A k (sheet s) (sheet z') I) :
    ColumnAt t s k z' I n := by
  have r := p.old.numeric
  have b : n ≤ U := j.trans_eq (widths a.sub.numeric.raw)
  have l := b.trans (p.depth_le h)
  have m := p.old.columns _ p.act p.atCut (p.old_hot h) _ l
  have c := r.track.present p.act p.atCut l
  have y := l.trans (r.track.distance p.act p.atCut)
  have d := r.sideBefore p.act p.atCut (p.old_hot h) (add_le_add_left y 1)
  have t' := r.sideBefore p.act p.atCut (p.old_hot h)
    (y.trans (le_add_of_nonneg_right (zero_bound _ _)))
  have u := a.below t'.1 (t'.2.trans_le p.bound)
  have v := a.below d.1 (d.2.trans_le p.bound)
  have cap := (add_le_add_right b (F I)).trans_eq p.last.symm
  have l' := a.warm_values p c cap h
  unfold ColumnAt
  dsimp only
  erw [u,v,l']
  constructor
  · intro g
    exact ⟨(m.1 g).1,(m.1 g).2.1,(p.shortened h H g b).1⟩
  intro f
  have ac : hot A (sheet w) (F I+n) := by
    have q : Arith.Moves.on A (sheet z') (F I+n) :=
      a.sub.numeric.inside c (by erw [a.code];exact cap)
    exact a.sub.recognized.old_hot q f
  refine ⟨(m.2 ac).1,?_⟩
  rcases b.eq_or_lt with m'|m'
  · erw [m',←p.last]
    exact a.warm h
  have le := (add_lt_add_right m' (F I)).trans_eq p.last.symm
  have e := p.shortened h H ((zero_bound _ _).trans_lt
    (Arith.Moves.lt_succ.mpr le_rfl)) (Arith.Moves.succ_le.mpr m')
  exact (a.below_map c le ac).trans ((m.2 ac).2.trans e.2.symm)

theorem outcome (H : Gauge W K P G) (c : Copies t k u w) : Result t v s k u z' := by
  refine ⟨?_,a.paint,a.copy p c,fun _ h _ => a.enter p h,?_⟩
  · erw [a.code];exact p.new.step
  intro i n l m j q
  rcases (p.fold.numeric.bounds _ n).eq_or_lt with e|e
  · subst i;exact a.final_column p H m q
  exact a.early p n l m e q

end Projection
#print axioms Projection.outcome
end GapStudy.ThreeSort.Local.Obj.Lab
