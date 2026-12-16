import ZThree.CapturedStatements

/-! The blocked-challenge test is bounded at exactly the same
price as the component tests of a reply. The row update has
already supplied the required uniform bound. -/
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

def Answerable (v : Generic W K P) (b r d : Obj D) (k : (A).N) (u : Obj D) :=
  ∃ w, partOf W b w ∧ Update t v b r d k u w

theorem cert_Answerable [_root_.Countable M.R] [_root_.Countable M.F]
    (r : Datum H τ x) (d : Datum H τ y) (k : Numeric H τ a) (u : Datum H τ z) :
    Statement H τ (fun v _ b s => Answerable t v b (x s) (y s) (a s) (z s)) := by
  refine Statement.project (Q:=fun v _ b s w =>
    Update t v b (x s) (y s) (a s) (z s) w) (d.pair u) ?_ ?_
  · exact cert_Update t r.fst d.fst k.fst u.fst (Datum.snd _ _)
  intro l _ S q f c w m v _ b h
  have e := c.pair (pair_ok _ _)
  exact h.inside H q (f.limit H.force.data.toWorking)
    (ordinal_lt.mp (f.allowed H.force.data.toWorking).2) e.1 e.2 m

def Good (G d : Obj D) := mem (natObj D (raw A (sheet d))) G

theorem cert_Good [_root_.Countable M.R] [_root_.Countable M.F] (d : Datum H τ x) :
    Ground H τ (fun s => Good t G (x s)) :=
  Datum.good (cert_raw (t:=t) (cert_sheet d))

#print axioms cert_Answerable
end GapStudy.ThreeSort.Local.Obj.Lab
