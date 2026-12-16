import YNext.Arity

/-! Bounded arithmetic at the old numeric interface, including
the actual Step, Supply and Reply predicates. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage mark Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}

theorem arith_raw {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.raw B.A (u0 y)) :=
  unary (F:=Arith.Moves.raw) @Arith.Moves.raw_def h0

theorem arith_tip {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.tip B.A (u0 y)) :=
  unary (F:=Arith.Moves.tip) @Arith.Moves.tip_def h0

theorem arith_P {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.P B.A (u0 y)) :=
  unary (F:=Arith.Moves.P) @Arith.Moves.P_def h0

theorem arith_base {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.base B.A (u0 y)) :=
  unary (F:=Arith.Moves.base) @Arith.Moves.base_def h0

theorem arith_len {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.len B.A (u0 y)) :=
  unary (F:=Arith.Moves.len) @Arith.Moves.len_def h0

theorem arith_normalizeBoard {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.normalizeBoard B.A (u0 y)) :=
  unary (F:=Arith.Moves.normalizeBoard) @Arith.Moves.normalizeBoard_def h0

theorem arith_pivot {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.pivot B.A (u0 y)) :=
  unary (F:=Arith.Moves.pivot) @Arith.Moves.pivot_def h0

theorem arith_center {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.center B.A (u0 y)) :=
  unary (F:=Arith.Moves.center) @Arith.Moves.center_def h0

theorem arith_minPt {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.minPt B.A (u0 y)) :=
  unary (F:=Arith.Moves.minPt) @Arith.Moves.minPt_def h0

theorem arith_count {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.count B.A (u0 y)) :=
  unary (F:=Arith.Moves.count) @Arith.Moves.count_def h0

theorem arith_period {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.period B.A (u0 y)) :=
  unary (F:=Arith.Moves.period) @Arith.Moves.period_def h0

theorem arith_slot {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.slot B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.slot) @Arith.Moves.slot_def h0 h1

theorem arith_rho {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.rho B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.rho) @Arith.Moves.rho_def h0 h1

theorem arith_q {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.q B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.q) @Arith.Moves.q_def h0 h1

theorem arith_p {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.p B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.p) @Arith.Moves.p_def h0 h1

theorem arith_e {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.e B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.e) @Arith.Moves.e_def h0 h1

theorem arith_φ {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.φ B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.φ) @Arith.Moves.φ_def h0 h1

theorem arith_pad {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.pad B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.pad) @Arith.Moves.pad_def h0 h1

theorem arith_done {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.done B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.done) @Arith.Moves.done_def h0 h1

theorem arith_side {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.side B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.side) @Arith.Moves.side_def h0 h1 h2

theorem arith_midLen {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Number B Γ (fun y => Arith.Moves.midLen B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  operation4 (F:=Arith.Moves.midLen) @Arith.Moves.midLen_def h0 h1 h2 h3

theorem arith_width {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Number B Γ (fun y => Arith.Moves.width B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  operation4 (F:=Arith.Moves.width) @Arith.Moves.width_def h0 h1 h2 h3

theorem arith_part {u0 u1 u2 u3 u4 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) (h4 : Number B Γ u4) :
    Number B Γ (fun y => Arith.Moves.part B.A (u0 y) (u1 y) (u2 y) (u3 y) (u4 y)) :=
  operation5 (F:=Arith.Moves.part) @Arith.Moves.part_def h0 h1 h2 h3 h4

theorem arith_Live {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.Live B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.Live) @Arith.Moves.Live_def h0

theorem arith_Normalize {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.Normalize B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.Normalize) @Arith.Moves.Normalize_def h0

theorem arith_Reach {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.Reach B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.Reach) @Arith.Moves.Reach_def h0

theorem arith_Route {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.Route B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.Route) @Arith.Moves.Route_def h0

theorem arith_Stem {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.Stem B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.Stem) @Arith.Moves.Stem_def h0

theorem arith_on {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.on B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.on) @Arith.Moves.on_def h0 h1

theorem arith_hot {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.hot B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.hot) @Arith.Moves.hot_def h0 h1

theorem arith_start {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.start B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.start) @Arith.Moves.start_def h0 h1

theorem arith_Gate {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Gate B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Gate) @Arith.Moves.Gate_def h0 h1

theorem arith_edge {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.edge B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.edge) @Arith.Moves.edge_def h0 h1 h2

theorem arith_Supply {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.Supply B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.Supply) @Arith.Moves.Supply_def h0 h1 h2

theorem arith_Reply {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.Reply B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.Reply) @Arith.Moves.Reply_def h0 h1 h2

theorem arith_closed {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.closed B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.closed) @Arith.Moves.closed_def h0 h1 h2

theorem arith_Step {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Def B.H Γ (fun y => Arith.Moves.Step B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  predicate4 (F:=Arith.Moves.Step) @Arith.Moves.Step_def h0 h1 h2 h3

theorem arith_Ray {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Def B.H Γ (fun y => Arith.Moves.Ray B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  predicate4 (F:=Arith.Moves.Ray) @Arith.Moves.Ray_def h0 h1 h2 h3

theorem arith_size {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.size B.A (u0 y)) :=
  unary (F:=Arith.size) @Arith.Moves.size_def h0

theorem arith_normalize {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.normalize B.A (u0 y)) :=
  unary (F:=Arith.normalize) @Arith.Moves.normalize_def h0

theorem arith_act {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.act B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.act) @Arith.Moves.act_def h0 h1

theorem arith_take {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.take B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.take) @Arith.Moves.take_def h0 h1
#print axioms arith_Step
end
end YNext.Inside.Language
