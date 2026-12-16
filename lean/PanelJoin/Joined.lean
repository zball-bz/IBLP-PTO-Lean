import ZThree.Authorize
import PanelTack.Empty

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


/-! Actual positions and outgoing maps on an attached board. There
is a single newly marked point, with possibly many hidden later
rows. No separate equality of the relay tables is assumed. -/
theorem cert_Tack {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Tack (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Tack
    (Arith.Moves.Tack_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


theorem cert_Receipt {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Receipt (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Receipt
    (Arith.Moves.Receipt_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2


theorem cert_Blue {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Blue (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Blue
    (Arith.Moves.Blue_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2


theorem cert_Silent {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Silent (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Silent
    (Arith.Moves.Silent_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


theorem cert_Agrees {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Agrees (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Agrees
    (Arith.Moves.Agrees_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2



structure Joined (t : History.TrueArithmetic M) (d s : Obj D) : Prop where
  numeric : Tack (digits D t) (sheet d) (sheet s)
  positions : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → pos s i=pos d i
  relays : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    hot (digits D t) (sheet d) i → J s i=J d i

theorem joined_iff : Joined t d s ↔ Tack A (sheet d) (sheet s) ∧
    (∀ i, Arith.Moves.on A (sheet d) i → pos s i=pos d i) ∧
    (∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i → J s i=J d i) :=
  ⟨fun a => ⟨a.numeric,a.positions,a.relays⟩,fun ⟨m,n,l⟩ => ⟨m,n,l⟩⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_nxt {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.nxt (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.nxt
    (Arith.Moves.nxt_def (coord (n:=1) 0)) h0


omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem cert_Joined (a : Datum H τ x) (b : Datum H τ y) :
    Ground H τ (fun z => Joined t (x z) (y z)) := by
  simp only [joined_iff]
  lab_form

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Joined.shared (a : Joined t d s) : Shared t d s (nxt A (sheet d)) :=
  ⟨a.numeric.early,fun _ _ n l => (a.relays _ n l).symm⟩

theorem Joined.ray (a : Joined t d s) (H : Gauge W K P G) (p : Board t d) (q : Board t s)
    (u : W.has d) (b : W.has s) (e : Ray A (sheet d) l y₀ b₀) :
    rayAt s y₀ b₀=rayAt d y₀ b₀ :=
  (a.shared.ray p q H u b e (p.live.1.stem.below e.active.1)).symm

#print axioms cert_Joined
#print axioms Joined.ray

end GapStudy.ThreeSort.Local.Obj.Lab
