import YNext.GameReturn
import PanelOne.Side
import PanelTack.Empty

/-! Bounded reading of the numerical row constructors and
preceding block predicate. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

theorem arith_nxt {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.nxt B.A (u0 y)) :=
  unary (F:=Arith.Moves.nxt) @Arith.Moves.nxt_def h0

theorem arith_twoRow {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.twoRow B.A (u0 y)) :=
  unary (F:=Arith.Moves.twoRow) @Arith.Moves.twoRow_def h0

theorem arith_paired {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.paired B.A (u0 y)) :=
  unary (F:=Arith.Moves.paired) @Arith.Moves.paired_def h0

theorem arith_blank {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.blank B.A (u0 y)) :=
  unary (F:=Arith.Moves.blank) @Arith.Moves.blank_def h0

theorem arith_append {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.append B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.append) @Arith.Moves.append_def h0 h1

theorem arith_two {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.two B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.two) @Arith.Moves.two_def h0 h1

theorem arith_prev {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.prev B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.prev) @Arith.Moves.prev_def h0 h1

theorem arith_threeRow {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.threeRow B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.threeRow) @Arith.Moves.threeRow_def h0 h1

theorem arith_row {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.row B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.row) @Arith.Moves.row_def h0 h1

theorem arith_nth {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.nth B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.nth) @Arith.Moves.nth_def h0 h1

theorem arith_flag {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.flag B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.flag) @Arith.Moves.flag_def h0 h1

theorem arith_three {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.three B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.three) @Arith.Moves.three_def h0 h1 h2

theorem arith_mate {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.mate B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.mate) @Arith.Moves.mate_def h0 h1 h2

theorem arith_block {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.block B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.block) @Arith.Moves.block_def h0 h1 h2

theorem arith_highThree {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.highThree B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.highThree) @Arith.Moves.highThree_def h0 h1 h2

theorem arith_PairRow {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.PairRow B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.PairRow) @Arith.Moves.PairRow_def h0

theorem arith_Literal {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.Literal B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.Literal) @Arith.Moves.Literal_def h0

theorem arith_Triple {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Triple B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Triple) @Arith.Moves.Triple_def h0 h1

theorem arith_Silent {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Silent B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Silent) @Arith.Moves.Silent_def h0 h1

theorem arith_Tack {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Tack B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Tack) @Arith.Moves.Tack_def h0 h1

theorem arith_Usual {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Usual B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Usual) @Arith.Moves.Usual_def h0 h1

theorem arith_Duet {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Duet B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Duet) @Arith.Moves.Duet_def h0 h1

theorem arith_Previous {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Def B.H Γ (fun y => Arith.Moves.Previous B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  predicate4 (F:=Arith.Moves.Previous) @Arith.Moves.Previous_def h0 h1 h2 h3
end
end YNext.Inside.Language
