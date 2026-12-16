import ZThree.LabLedger

/-! Literal in-stage reading. Only a position can be replaced
by the top symbol. All set graphs are actual elements of the
stage being queried. -/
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

variable {v : Generic W K P}

def Lower (x y : Obj D) := x≠top D ∧ (y=top D ∨ before x y)

theorem cert_Lower (h : Datum H τ x) (k : Datum H τ y) :
    Ground H τ (fun z => Lower (x z) (y z)) := by
  unfold Lower
  lab_form

def Permitted (v : Generic W K P) (i d : Obj D) :=
  ∀ j, Arith.Moves.on A (sheet d) j →
    (pos d j=top D ∨ v.position (pos d j)) ∧
    (pos d j=top D → mem (natObj D (Arith.Moves.slot A (sheet d) j)) i)

def Ordered (d : Obj D) :=
  ∀ x y, edge A (sheet d) x y →
    (Arith.Moves.slot A (sheet d) y=0 → Lower (pos d x) (pos d y)) ∧
    (Arith.Moves.slot A (sheet d) y≠0 → pos d x=pos d y)

def Stacked (v : Generic W K P) (b d : Obj D) :=
  ∀ j, Arith.Moves.on A (sheet d) j → hot A (sheet d) j →
    pos d j≠top D ∧ pos d (Arith.Moves.e A (sheet d) j)≠top D ∧
    pos d (Arith.Moves.p A (sheet d) j)≠top D ∧
    Pass v (pos d (Arith.Moves.e A (sheet d) j)) (pos d (Arith.Moves.p A (sheet d) j))
      (pos d j) (J d j) ∧
    AllBelow (pos d (rho A (sheet d) j)) (rayAt d (rho A (sheet d) j) j) ∧
    (j=tip A (sheet d) → Room K b (pos d (Arith.Moves.e A (sheet d) j))) ∧
    ∀ l, edge A (sheet d) j l →
      FitsAt K b (pos d (Arith.Moves.e A (sheet d) j)) (pos d l) (J d j)

structure Visible (v : Generic W K P) (b i d : Obj D) : Prop where
  board : Board t d
  room : Permitted t v i d
  follows : Ordered t d
  hot : Stacked t v b d

theorem visible_iff :
    Visible t v s i d ↔ Board t d ∧ Permitted t v i d ∧ Ordered t d ∧ Stacked t v s d :=
  ⟨fun q => ⟨q.board,q.room,q.follows,q.hot⟩,fun ⟨w,a,b,c⟩ => ⟨w,a,b,c⟩⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_Permitted (p : Datum H τ x) (q : Datum H τ y) :
    Statement H τ (fun v _ _ z => Permitted t v (x z) (y z)) := by
  unfold Permitted
  lab_form

theorem cert_Ordered (p : Datum H τ x) :
    Ground H τ (fun z => Ordered t (x z)) := by
  unfold Ordered
  lab_form

theorem cert_Stacked (p : Datum H τ x) :
    Statement H τ (fun v _ b z => Stacked t v b (x z)) := by
  unfold Stacked
  lab_form

theorem cert_Visible (p : Datum H τ x) (q : Datum H τ y) :
    Statement H τ (fun v _ b z => Visible t v b (x z) (y z)) := by
  simp only [visible_iff]
  lab_form

theorem legal_written (H : Gauge W K P G) :
    Statement H (extra (OneArg D)) (fun v _ b z => Visible t v b z.1 z.2) :=
  cert_Visible t (Datum.var (x:=id) (τ:=OneArg D) rfl).fst (Datum.snd _ _)

#print axioms legal_written
end GapStudy.ThreeSort.Local.Obj.Lab
