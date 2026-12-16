import ZThree.PaintDisplay

/-! Challenges and replies on actual positions. The upper
endpoint no longer occurs in the tests. Bounds are imposed
separately when passing to a particular gamma cell. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {v : Generic W K P} {θ : Query}

structure SuppliesBoard (d : Obj D) (k : (A).N) (u : Obj D) : Prop where
  gate : Gate A k (sheet d)
  supply : Supply A k (sheet d) (sheet u)
  points : ∀ i, Arith.Moves.on A (sheet d) i → i < Arith.Moves.P A k →
    pos u (Arith.Moves.φ A k i)=pos d i
  graphs : ∀ i, Arith.Moves.on A (sheet d) i → i < Arith.Moves.P A k → hot A (sheet d) i →
    rayAt u (Arith.Moves.e A (sheet d) i) (Arith.Moves.φ A k i)=J d i
  limited : hot A (sheet u) (tip A (sheet u)) →
    Limited (J d (Arith.Moves.q A (sheet d) (Arith.Moves.P A k))) (J u (tip A (sheet u)))

structure Challenge (v : Generic W K P) (G : Obj D) (θ : Query)
    (d : Obj D) (k : (A).N) (u : Obj D) : Prop where
  boundary : SuppliesBoard t d k u
  earlier : Cert v G θ (cutAt t d k) (cutSlot t d k) u

def Copies (k : (A).N) (u w : Obj D) :=
  ∀ i, i < Arith.Moves.φ A k (Arith.Moves.P A k) → Arith.Moves.on A (sheet w) i →
    pos w i=pos u i ∧ (hot A (sheet w) i → J w i=J u i)

structure Result (v : Generic W K P) (d : Obj D) (k : (A).N) (u w : Obj D) : Prop where
  step : Step A (sheet d) k (sheet u) (sheet w)
  paint : Paint t v w
  copy : Copies t k u w
  bases : OldPoints t d k w
  new : NewPoints t d k w

variable {t} {k : (digits D t).N}

theorem Challenge.bound (p : Challenge t v G θ d k u) (a : Board t d) :
    before (cutAt t d k) d := a.pos_lt p.boundary.gate.cut

theorem Challenge.cell (p : Challenge t v G θ d k u) (a : Board t d)
    (w : W.has d) (r : Plays t H v θ) :
    Win v G θ (cutAt t d k) (cutSlot t d k) (display (cutAt t d k) u) :=
  p.earlier.literal r (Scope.lower w (p.bound a))

theorem Challenge.owned (p : Challenge t v G θ d k u) (a : Board t d)
    (w : W.has d) (H : Gauge W K P G) : W.has u :=
  p.earlier.owned H (Scope.lower w (p.bound a))

theorem Challenge.room (p : Challenge t v G θ d k u) (a : Board t d)
    (w : W.has d) (r : Plays t H v θ) : RoomFor t (cutAt t d k) (cutSlot t d k) u :=
  p.earlier.room r (Scope.lower w (p.bound a))

theorem Challenge.paint [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Challenge t v G θ d k u) (a : Board t d)
    (w : W.has d) (r : Plays t H v θ) : Paint t v u :=
  p.earlier.paint r (Scope.lower w (p.bound a))

theorem Result.icon (q : Result t v d k u w) {i : (A).N} (h : Arith.Moves.on A (sheet d) i)
    (l : Arith.Moves.P A k ≤ i) : pos w (Arith.Moves.φ A k i)=pos d i := q.bases i h l

#print axioms Challenge.paint
end GapStudy.ThreeSort.Local.Obj.Lab
