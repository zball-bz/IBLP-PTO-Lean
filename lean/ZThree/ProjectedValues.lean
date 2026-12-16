import ZThree.ProjectedBoard

/-! The old coordinates of the projected reply agree through
the whole common prefix, including the last real mark if the
outgoing graph survives. -/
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

theorem below (m' : Arith.Moves.on A (sheet w) m) (l : m < tip A N) :
    pos z' m=pos w m :=
  a.sub.recognized.below m' (by erw [a.code];exact l)

theorem below_map (m' : Arith.Moves.on A (sheet w) m) (l : m < tip A N)
    (h : hot A (sheet w) m) : J z' m=J w m := by
  have d : m < tip A (sheet z') := by erw [a.code];exact l
  exact a.sub.relays _ (a.sub.numeric.inside m' d.le) d
    (((a.sub.numeric.common.before _ d).hot m').mp h)

theorem hot_below (m' : Arith.Moves.on A (sheet w) m) (l : m < tip A N)
    (h : hot A (sheet z') m) : hot A (sheet w) m :=
  ((a.sub.numeric.common.before _ (by erw [a.code];exact l)).hot m').mpr h

include p

theorem warm_values (m' : Arith.Moves.on A (sheet w) m) (l : m ≤ tip A N)
    (h : hot A (sheet s) I) : pos z' m=pos w m := by
  rcases l.eq_or_lt with rfl|l
  · have q := a.sub.recognized.same_hot a.sub.numeric.last
    have d : hot A (sheet z') (tip A (sheet z')) := by erw [a.code];exact p.hot_tip.mpr h
    have y := q d
    erw [a.code] at y
    exact y
  exact a.below m' l

theorem enter (m' : Arith.Moves.on A (sheet s) m) :
    pos z' (F m)=pos s m := by
  have f := p.fold.numeric.sub m'
  have x := (p.old.numeric.track.icon f).marked
  rcases (p.fold.numeric.bounds _ m').eq_or_lt with rfl|l
  · by_cases h : hot A (sheet s) I
    · erw [a.warm_values p x p.bound h,p.old.points _ f,p.fold.recognized.same_hot m' h]
    have y := a.cold h
    erw [p.cold_formula h] at y
    exact y
  have e := p.old.numeric.gate.strict f p.act l
  exact (a.below x (e.trans_le p.bound)).trans
    ((p.old.points _ f).trans (p.fold.positions _ m' l).symm)

theorem copy (r : Copies t k u w) : Copies t k u z' := by
  intro i l m
  have e := l.trans_le p.head_le
  have x := a.sub.numeric.sub m
  have b := r _ l x
  exact ⟨(a.below x e).trans b.1,fun v =>
    (a.below_map x e (a.hot_below x e v)).trans (b.2 (a.hot_below x e v))⟩

end Projection
#print axioms Projection.enter
#print axioms Projection.copy
end GapStudy.ThreeSort.Local.Obj.Lab
