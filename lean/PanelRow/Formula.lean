import PanelRow.Read
import ZThree.PairingTest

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
    {i₀ j₀ k m n l b₀ y₀ x₀ R S V : (digits D t).N}

variable {ψ : Query} {δ β γ : Obj D}


theorem cert_Work {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Work (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Work
    (Arith.Moves.Work_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_Cell {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.Cell (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.Cell
    (Arith.Moves.Cell_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_Liftable {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Liftable (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Liftable
    (Arith.Moves.Liftable_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_Exit {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Exit (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Exit
    (Arith.Moves.Exit_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2


variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_shortStep {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.shortStep (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.shortStep
    (Arith.Moves.shortStep_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


theorem cert_RowLabel (p : Datum H τ x) (q : Numeric H τ a)
    (m : Datum H τ y) (k : Datum H τ z) :
    Ground H τ (fun w => RowLabel t (x w) (a w) (y w) (z w)) := by
  have h : Ground H τ (fun w =>
      Arith.Moves.Work A (sheet (x w)) (a w) ∧
      (∀ i j l, Arith.Moves.Cell A (a w) i j l →
        MapsTo (z w) (pos (x w) (pivot A (a w))) (y w) (pos (x w) i) (pos (x w) l)) ∧
      ∀ i j l, Arith.Moves.Cell A (a w) i j l → Arith.Moves.slot A (sheet (x w)) j=0 →
        rayAt (x w) j l=Branch.trim (pos (x w) j) (z w)) := by row_form
  exact Ground.cast h fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,
    fun g => ⟨g.numeric,g.twins,g.closed⟩⟩

variable [Reports H ψ]
theorem cert_Usable (p : Datum H τ x) (q : Numeric H τ a)
    (m : Datum H τ y) (k : Datum H τ z) :
    Statement H τ (fun v θ _ w => Usable t v G θ ψ (x w) (a w) (y w) (z w)) := by
  unfold Usable
  row_form

def StableRow (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query)
    (c r g d s : Obj D) :=
  Quiet t c r d s ∧ ∃ R, Usable t v G θ ψ d R c g ∧
    exitSlot t d R=r ∧ Arith.Moves.slot (digits D t) (sheet d) (center (digits D t) R)≠0 ∧
      sheet s=shortStep (digits D t) (sheet d) R

theorem stable_support (H : Gauge W K P G) [Reports H ψ] (v : Generic W K P) (θ : Query)
    (h : W.has c) (m : Here r) (u : W.has g) :
    v.Supported (TwoArg D) (fun x => StableRow t v G θ ψ c r g x.1 x.2) := by
  have a : Statement H (extra (extra (extra (TwoArg D)))) (fun v θ _ x =>
       StableRow t v G θ ψ x.1.1.2 x.1.2 x.2 x.1.1.1.1 x.1.1.1.2) := by
    unfold StableRow
    row_form
  exact (a.supported v θ (Mark.const H.numbers.zero)).comp
    ((((Subst.refl W (TwoArg D)).bind (Mark.const h)).bind
      (Mark.const (Scope.down H.numbers.omega m))).bind (Mark.const u))

#print axioms stable_support

end GapStudy.ThreeSort.Local.Obj.Lab
