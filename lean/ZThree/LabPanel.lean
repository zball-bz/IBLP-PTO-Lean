import ZThree.LabWords
import PanelA.Unique

/-! Connecting the concrete number-coded board and block terms
to the bounded set-valued language. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

open scoped Arith.Moves
noncomputable def digits (D : Basis M) (t : History.TrueArithmetic M) := Arith.model D.B.ar.raw t
variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_raw {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.raw (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.raw
    (Arith.Moves.raw_def (coord (n:=1) 0)) h0


omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem cert_Gate {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Gate (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Gate
    (Arith.Moves.Gate_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


#print axioms cert_Gate
#print axioms cert_raw
theorem cert_tip {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.tip (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.tip
    (Arith.Moves.tip_def (coord (n:=1) 0)) h0

theorem cert_table {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.table (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.table
    (Arith.Moves.table_def (coord (n:=1) 0)) h0

theorem cert_pivot {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.pivot (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.pivot
    (Arith.Moves.pivot_def (coord (n:=1) 0)) h0

theorem cert_center {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.center (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.center
    (Arith.Moves.center_def (coord (n:=1) 0)) h0

theorem cert_father {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.father (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.father
    (Arith.Moves.father_def (coord (n:=1) 0)) h0

theorem cert_minPt {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.minPt (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.minPt
    (Arith.Moves.minPt_def (coord (n:=1) 0)) h0

theorem cert_count {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.count (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.count
    (Arith.Moves.count_def (coord (n:=1) 0)) h0

theorem cert_period {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.period (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.period
    (Arith.Moves.period_def (coord (n:=1) 0)) h0

theorem cert_pts {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.pts (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.pts
    (Arith.Moves.pts_def (coord (n:=1) 0)) h0

theorem cert_marks {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.marks (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.marks
    (Arith.Moves.marks_def (coord (n:=1) 0)) h0

theorem cert_X {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.X (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.X
    (Arith.Moves.X_def (coord (n:=1) 0)) h0

theorem cert_copies {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.copies (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.copies
    (Arith.Moves.copies_def (coord (n:=1) 0)) h0

theorem cert_ctrl {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.ctrl (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.ctrl
    (Arith.Moves.ctrl_def (coord (n:=1) 0)) h0

theorem cert_P {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.P (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.P
    (Arith.Moves.P_def (coord (n:=1) 0)) h0

theorem cert_base {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.base (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.base
    (Arith.Moves.base_def (coord (n:=1) 0)) h0

theorem cert_Q {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.Q (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.Q
    (Arith.Moves.Q_def (coord (n:=1) 0)) h0

theorem cert_normalizeBoard {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.normalizeBoard (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.normalizeBoard
    (Arith.Moves.normalizeBoard_def (coord (n:=1) 0)) h0

theorem cert_len {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.len (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.len
    (Arith.Moves.len_def (coord (n:=1) 0)) h0

theorem cert_rest {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.Moves.rest (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.Moves.rest
    (Arith.Moves.rest_def (coord (n:=1) 0)) h0

theorem cert_node {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.node (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.node
    (Arith.Moves.node_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_slot {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.slot (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.slot
    (Arith.Moves.slot_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_rho {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.rho (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.rho
    (Arith.Moves.rho_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_row {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.row (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.row
    (Arith.Moves.row_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_p {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.p (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.p
    (Arith.Moves.p_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_q {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.q (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.q
    (Arith.Moves.q_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_e {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.e (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.e
    (Arith.Moves.e_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_φ {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.φ (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.φ
    (Arith.Moves.φ_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_pad {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.pad (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.pad
    (Arith.Moves.pad_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_done {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.done (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.done
    (Arith.Moves.done_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_change {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.change (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.change
    (Arith.Moves.change_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_execute {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.execute (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.execute
    (Arith.Moves.execute_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_nth {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.nth (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.nth
    (Arith.Moves.nth_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_cons {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.cons (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.cons
    (Arith.Moves.cons_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_side {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Numeric H τ (fun u => Arith.Moves.side (digits D t) (a0 u) (a1 u) (a2 u)) :=
  op3 (t:=t) Arith.Moves.side
    (Arith.Moves.side_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_between {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Numeric H τ (fun u => Arith.Moves.between (digits D t) (a0 u) (a1 u) (a2 u)) :=
  op3 (t:=t) Arith.Moves.between
    (Arith.Moves.between_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_width {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Numeric H τ (fun u => Arith.Moves.width (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  op4 (t:=t) Arith.Moves.width
    (Arith.Moves.width_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_mid {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Numeric H τ (fun u => Arith.Moves.mid (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  op4 (t:=t) Arith.Moves.mid
    (Arith.Moves.mid_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_midLen {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Numeric H τ (fun u => Arith.Moves.midLen (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  op4 (t:=t) Arith.Moves.midLen
    (Arith.Moves.midLen_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_atStep {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Numeric H τ (fun u => Arith.Moves.atStep (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  op4 (t:=t) Arith.Moves.atStep
    (Arith.Moves.atStep_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_part {a0 a1 a2 a3 a4 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) (h4 : Numeric H τ a4) :
    Numeric H τ (fun u => Arith.Moves.part (digits D t) (a0 u) (a1 u) (a2 u) (a3 u) (a4 u)) :=
  op5 (t:=t) Arith.Moves.part
    (Arith.Moves.part_def (coord (n:=5) 0) (coord (n:=5) 1) (coord (n:=5) 2) (coord (n:=5) 3) (coord (n:=5) 4)) h0 h1 h2 h3 h4


theorem cert_size {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.size (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.size
    (Arith.Moves.size_def (coord (n:=1) 0)) h0

theorem cert_drop {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.drop (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.drop
    (Arith.Moves.drop_def (coord (n:=1) 0)) h0

theorem cert_normalize {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Numeric H τ (fun u => Arith.normalize (digits D t) (a0 u)) :=
  op1 (t:=t) Arith.normalize
    (Arith.Moves.normalize_def (coord (n:=1) 0)) h0

theorem cert_take {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.take (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.take
    (Arith.Moves.take_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_act {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.act (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.act
    (Arith.Moves.act_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


omit [_root_.Countable M.R] [_root_.Countable M.F] 
section
theorem cert_Stem {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Ground H τ (fun u => Arith.Moves.Stem (digits D t) (a0 u)) :=
  test1 (t:=t) Arith.Moves.Stem
    (Arith.Moves.Stem_def (coord (n:=1) 0)) h0

theorem cert_Route {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Ground H τ (fun u => Arith.Moves.Route (digits D t) (a0 u)) :=
  test1 (t:=t) Arith.Moves.Route
    (Arith.Moves.Route_def (coord (n:=1) 0)) h0

theorem cert_Covers {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Ground H τ (fun u => Arith.Moves.Covers (digits D t) (a0 u)) :=
  test1 (t:=t) Arith.Moves.Covers
    (Arith.Moves.Covers_def (coord (n:=1) 0)) h0

theorem cert_Live {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Ground H τ (fun u => Arith.Moves.Live (digits D t) (a0 u)) :=
  test1 (t:=t) Arith.Moves.Live
    (Arith.Moves.Live_def (coord (n:=1) 0)) h0

theorem cert_Reach {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Ground H τ (fun u => Arith.Moves.Reach (digits D t) (a0 u)) :=
  test1 (t:=t) Arith.Moves.Reach
    (Arith.Moves.Reach_def (coord (n:=1) 0)) h0

theorem cert_Normalize {a0 : X → M.N}
    (h0 : Numeric H τ a0) :
    Ground H τ (fun u => Arith.Moves.Normalize (digits D t) (a0 u)) :=
  test1 (t:=t) Arith.Moves.Normalize
    (Arith.Moves.Normalize_def (coord (n:=1) 0)) h0

theorem cert_on {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.on (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.on
    (Arith.Moves.on_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_start {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.start (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.start
    (Arith.Moves.start_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_hot {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.hot (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.hot
    (Arith.Moves.hot_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_occurs {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.occurs (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.occurs
    (Arith.Moves.occurs_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_Hot {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Hot (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Hot
    (Arith.Moves.Hot_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_initial {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.initial (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.initial
    (Arith.Moves.initial_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_GoodStar {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.GoodStar (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.GoodStar
    (Arith.Moves.GoodStar_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_CanSend {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.CanSend (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.CanSend
    (Arith.Moves.CanSend_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_Same {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Ground H τ (fun u => Arith.Moves.Same (digits D t) (a0 u) (a1 u)) :=
  test2 (t:=t) Arith.Moves.Same
    (Arith.Moves.Same_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1

theorem cert_edge {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.edge (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.edge
    (Arith.Moves.edge_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_closed {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.closed (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.closed
    (Arith.Moves.closed_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_Supply {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Supply (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Supply
    (Arith.Moves.Supply_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_Reply {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Reply (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Reply
    (Arith.Moves.Reply_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_Identical {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Identical (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Identical
    (Arith.Moves.Identical_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_LowSide {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.LowSide (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.LowSide
    (Arith.Moves.LowSide_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_Track {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.Track (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.Track
    (Arith.Moves.Track_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_descends {a0 a1 a2 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) :
    Ground H τ (fun u => Arith.Moves.descends (digits D t) (a0 u) (a1 u) (a2 u)) :=
  test3 (t:=t) Arith.Moves.descends
    (Arith.Moves.descends_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2)) h0 h1 h2

theorem cert_Ray {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.Ray (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.Ray
    (Arith.Moves.Ray_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_RunHot {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.RunHot (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.RunHot
    (Arith.Moves.RunHot_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_LowCopy {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.LowCopy (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.LowCopy
    (Arith.Moves.LowCopy_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_Step {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.Step (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.Step
    (Arith.Moves.Step_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_Leg {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.Leg (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.Leg
    (Arith.Moves.Leg_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_Rejoin {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.Rejoin (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.Rejoin
    (Arith.Moves.Rejoin_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_strand {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.strand (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.strand
    (Arith.Moves.strand_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3

theorem cert_Icon {a0 a1 a2 a3 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) :
    Ground H τ (fun u => Arith.Moves.Icon (digits D t) (a0 u) (a1 u) (a2 u) (a3 u)) :=
  test4 (t:=t) Arith.Moves.Icon
    (Arith.Moves.Icon_def (coord (n:=4) 0) (coord (n:=4) 1) (coord (n:=4) 2) (coord (n:=4) 3)) h0 h1 h2 h3


end
#print axioms cert_Step
end GapStudy.ThreeSort.Local.Obj.Lab
