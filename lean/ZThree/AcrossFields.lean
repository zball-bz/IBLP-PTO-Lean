import ZThree.PairingTest

/-! The inverse collapse takes the arithmetic skeleton and every
individual position of a displayed board to their actual values
at the large endpoint. The image of a set is used only through
the entry and pair tests included in the hull. -/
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

variable {B : Space D} {ψ : Query} {ps : List Query}

namespace Crossing
variable (U : Span W K B P G θ)

theorem pair_image {x y : Obj D} (m : Inside U.B (pair x y)) :
    U.j (pair x y)=pair (U.j x) (U.j y) :=
  (U.inv.paired U.matchUp.toCondensed U.care m (m.before (before_pair _ _).1)
    (m.before (before_pair _ _).2)).mpr rfl

theorem first_fields (a : Body d) (b : Body s) (l : Inside U.B s) (e : U.j s=d) :
    sheet s=sheet d ∧ U.j (labels s)=labels d := by
  have h : Inside U.B (board D (sheet s) (labels s) (arrows s) (rays s)) :=
    Eq.mp (congrArg (Inside U.B) b) l
  have v := h.before (before_pair _ _).2
  have t := (congrArg U.j b).symm.trans (e.trans a)
  unfold board at t
  rw [pair_image U h,pair_image U v,U.omega_fix (nat_mem _ _)] at t
  have k := pair_injective t
  exact ⟨nat_inj D k.1,(pair_injective k.2).1⟩

theorem positions (z : U.Checked ps)
    (a : Board t d) (b : Board t s) (l : Inside U.B s) (e : U.j s=d)
    (m : Arith.Moves.on A (sheet d) n) : U.j (pos s n)=pos d n := by
  obtain ⟨q,u⟩ := first_fields U a.body b.body l e
  have w : Arith.Moves.on A (sheet s) n := q.symm ▸ m
  have i := U.inv.entry U.matchUp.toCondensed z.2.1 (l.before b.body.fields.1)
    (U.count_here (nat_mem D n)) (l.before (b.pos_lt w))
  have j := i.mpr (Writes.entry b.labels w)
  erw [u,U.omega_fix (nat_mem _ _)] at j
  exact ((Writes.read a.labels (nat_inj D)).mp j).2.symm

theorem display_top (z : U.Checked ps)
    (a : Board t d) (b : Board t s) (l : Inside U.B s) (e : U.j s=d)
    (m : Arith.Moves.on A (sheet d) n) : pos s n=top D ↔ pos d n=top D := by
  have h := first_fields U a.body b.body l e
  have g := U.inv.inject (l.before (b.pos_lt (i:=n) (h.1.symm ▸ m)))
    (U.count_here (nat_mem D D.B.zero))
  rw [positions U z a b l e m,U.omega_fix (nat_mem _ _)] at g
  exact g.symm

end Crossing
#print axioms Crossing.positions
end GapStudy.ThreeSort.Local.Obj.Lab
