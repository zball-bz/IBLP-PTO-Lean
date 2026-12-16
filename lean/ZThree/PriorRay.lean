import ZThree.SingleRow

/-! Preserved values in the sequence of preceding whole blocks.
The first image of a red source has the corresponding restricted
composite, even if its first point is not the old family base.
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
variable {R : (digits D t).N} {ψ : Query}
local notation "BL" => Arith.Moves.block A (sheet d) R n
local notation "PI" => pivot A R
local notation "MN" => minPt A R


theorem trim_mono_left {a b : Obj D} (e : before a b ∨ a=b) :
    trim a (trim b g)=trim a g := by
  rcases e with e|rfl
  · exact trim_twice e
  refine (trimmed _ _).1.eq (trimmed _ _).1 fun _ _ =>
    at_trim.trans (and_iff_right_of_imp fun h => (at_trim.mp h).1)

namespace Prior
variable (p : Prior t d R n w)
include p

theorem point (a : Arith.Moves.on A (sheet d) m) : pos w (prev A BL m)=pos d m := by
  rcases p with ⟨rfl,rfl⟩|⟨i,rfl,f⟩
  · erw [Arith.Moves.prev_zero]
  erw [Arith.Moves.prev_next]
  exact f.points _ a

theorem fixed_value (l : Literal A R) (a : Arith.Moves.on A (sheet d) m)
    (b : m < MN) : pos w m=pos d m := by
  have g := p.point a
  erw [p.numeric.fixed l b] at g
  exact g

theorem open_graph (q : Board t d) (l : Literal A R) (a : Arith.Moves.on A (sheet d) m)
    (b : m < PI) (z : hot A (sheet d) m) :
    rayAt w (Arith.Moves.e A (sheet d) m) (prev A BL m)=J d m := by
  rcases p with ⟨rfl,rfl⟩|⟨i,rfl,f⟩
  · erw [Arith.Moves.prev_zero];exact q.sole a z
  erw [Arith.Moves.prev_next]
  exact f.rejoin _ a (by unfold nextBlock;erw [blockP l];exact b) z

theorem fixed_graph (q : Board t d) (l : Literal A R) (a : Arith.Moves.on A (sheet d) m)
    (b : m < PI) (e : m < MN) (z : hot A (sheet d) m) :
    rayAt w (Arith.Moves.e A (sheet d) m) m=J d m := by
  have f := p.open_graph q l a b z
  erw [p.numeric.fixed l e] at f
  exact f

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem first_map (H : Gauge W K P G) (a : Paint t v d) (b : Paint t v w)
    (z : W.has d) (q : W.has w)
    (e : edge A (sheet d) i₀ j₀) (r : Ray A (sheet d) j₀ j₀ m)
    (s : rayAt d j₀ m=trim (pos d j₀) g) :
    ∃ y, edge A (sheet w) (prev A BL i₀) y ∧
      Ray A (sheet w) y y (prev A BL m) ∧
      rayAt w y (prev A BL m)=trim (pos w y) g := by
  rcases p with ⟨rfl,rfl⟩|⟨i,rfl,f⟩
  · erw [Arith.Moves.prev_zero,Arith.Moves.prev_zero]
    exact ⟨_,e,r,s⟩
  erw [Arith.Moves.prev_next,Arith.Moves.prev_next]
  have y : Travel t v d (nextBlock t d R i) w := ⟨f,a,b,z,q⟩
  have h := y.numeric.partAfter e
  have u := y.numeric.atFirst r
  have c := y.carry_first H r
  dsimp only at c
  have v := b.nonlater H q h.right (y.numeric.track.icon e.right).marked
    (y.numeric.first_le e.right ((zero_bound _ _).trans_lt e.lt))
  erw [y.points _ e.right] at v
  erw [s,trim_mono_left v] at c
  exact ⟨_,h,u,c⟩

end Prior
#print axioms Prior.first_map
end GapStudy.ThreeSort.Local.Obj.Lab
