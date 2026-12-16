import ZThree.ProjectedValues

/-! Every hot family strictly before the shortened tip is wholly
preserved. This includes all initial graph restrictions. -/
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

def ColumnAt (t : History.TrueArithmetic M) (s : Obj D) (k : M.N) (z : Obj D)
    (i j : (digits D t).N) :=
  let B := digits D t
  (0 < j → pos z (side B k i j)≠top D ∧
    pos z (Arith.Moves.φ B k i+j)≠top D ∧
    At (J s i) (pos z (side B k i j)) (pos z (Arith.Moves.φ B k i+j))) ∧
  (hot B (sheet z) (Arith.Moves.φ B k i+j) →
    pos z (side B k i (j+1))≠top D ∧
    J z (Arith.Moves.φ B k i+j)=trim (pos z (side B k i (j+1))) (J s i))

namespace Projection
variable {z' : Obj D} (a' : Projection t v s k w N z') (p : Backing t v d s k u w N)
include a' p

theorem early (i : Arith.Moves.on A (sheet s) m) (l : Arith.Moves.P A k ≤ m)
    (h : hot A (sheet s) m) (b : m < I) (j : n ≤ width A k (sheet s) (sheet z') m) :
    ColumnAt t s k z' m n := by
  have g := p.fold.numeric
  have k' := g.common.before _ b
  have old := g.sub i
  have r := p.old.numeric
  have x := (k'.hot old).mpr h
  have e := raw_width g.raw.symm a'.sub.numeric.raw.symm k' old k
  have d' := j.trans_eq e.symm
  have z := p.old.columns m old l x n d'
  have m0 := (r.gate.strict old p.act b).trans_le p.bound
  have nm := d'.trans (r.track.distance old l)
  have on' := r.track.present old l d'
  have lt := ((add_le_add_right nm _).trans_lt (r.gate.disjoint l b)).trans_le p.bound
  have c := r.sideBefore old l x (nm.trans (le_add_of_nonneg_right (zero_bound _ _)))
  have d1 := r.sideBefore old l x (add_le_add_left nm 1)
  have s0 := a'.below c.1 (c.2.trans m0)
  have s1 := a'.below d1.1 (d1.2.trans m0)
  have u := a'.below on' lt
  have e' := p.fold.relays _ i b h
  unfold ColumnAt
  dsimp only
  erw [s0,s1,u,e']
  refine ⟨z.1,?_⟩
  intro g
  have n' := a'.hot_below on' lt g
  erw [a'.below_map on' lt n']
  exact z.2 n'

end Projection
#print axioms Projection.early
end GapStudy.ThreeSort.Local.Obj.Lab
