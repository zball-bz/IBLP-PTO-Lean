import ZThree.SameCut

/-! A usable complex row. The geometrical pivot matching and
the numerical red-star paths come from the original diagram.
One actual guide specifies the matched positions and the entire
map required on every red ray. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}


noncomputable def exitSlot (t : History.TrueArithmetic M) (d : Obj D) (R : M.N) :=
  natObj D (Arith.Moves.slot (digits D t) (sheet d) (pivot (digits D t) R))

structure PairedRow (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D)
    (θ ψ : Query) (d : Obj D) (R : M.N) (c g : Obj D) : Prop where
  numeric : Duet (digits D t) (sheet d) R
  guide : Guide v G θ ψ (pos d (minPt (digits D t) R)) (pos d (pivot (digits D t) R)) c g
    (exitSlot t d R)
  points : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    minPt (digits D t) R ≤ i → i < pivot (digits D t) R →
    MapsTo g (pos d (pivot (digits D t) R)) c (pos d i)
      (pos d (mate (digits D t) (sheet d) R i))
  relays : ∀ i j, edge (digits D t) (sheet d) i j →
    minPt (digits D t) R ≤ i → j ≤ pivot (digits D t) R →
    Arith.Moves.slot (digits D t) (sheet d) j=0 →
    rayAt d j (mate (digits D t) (sheet d) R i)=trim (pos d j) g

variable {R : (digits D t).N} {ψ : Query}
local notation "BL" => Arith.Moves.block A (sheet d) R n
local notation "PI" => pivot A R
local notation "MN" => minPt A R

theorem Paint.bound_map [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Paint t v d) (H : Gauge W K P G) (h : W.has d)
    (e : edge A (sheet d) i₀ j₀) (m : hot A (sheet d) i₀)
    (a : Arith.Moves.on A (sheet d) n) (l : j₀ ≤ n) :
    Held (pos d (Arith.Moves.e A (sheet d) i₀)) (pos d n) (J d i₀) := by
  have f := p.given _ _ e m
  exact (p.nonlater H h e.right a l).elim f.up (fun q => q ▸ f)

namespace PairedRow
variable (p : PairedRow t v G θ ψ d R c g) (X : Paint t v d) (H : Gauge W K P G)
    (u : W.has d) (q : Prior t d R n w) (a : Gate (digits D t) (Arith.Moves.block (digits D t) (sheet d) R n) (sheet d))
include p X H u q a
variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem point (h : Arith.Moves.on A (sheet d) m) (l : m < PI) :
    MapsTo g (cutAt t d BL) c (pos d m) (pos w (Arith.Moves.φ A BL m)) := by
  unfold cutAt
  erw [blockP p.numeric.literal]
  rcases lt_or_ge m MN with e|e
  · erw [a.old (i:=m) (by erw [blockBase p.numeric.literal];exact e),
      q.fixed_value p.numeric.literal h e]
    exact .inl (p.guide.fixes _ (X.fresh H u h p.numeric.first e p.numeric.zero))
  have y := p.numeric.pair _ h e l
  erw [p.numeric.site a h e l,q.point y.marked]
  exact p.points _ h e l

end PairedRow
#print axioms PairedRow.point
end GapStudy.ThreeSort.Local.Obj.Lab
